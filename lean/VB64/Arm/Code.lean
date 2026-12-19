import VB64.Arm.Isa
import VB64.Alphabet

/-
  AArch64 implementations (untrusted: everything here is proven correct).

  ABI (AAPCS64):
    size_t    vb64_encode_neon(uint8_t *dst, const uint8_t *src, size_t n)
    ptrdiff_t vb64_decode_neon(uint8_t *dst, const uint8_t *src, size_t n)

  The alphabet is a parameter, and `Raw` programs leave out the padding.
  `vb64url_encode_neon` and `vb64url_decode_neon` are the raw programs with
  the URL-safe alphabet.

  Register roles: x0 dst cursor, x1 src cursor, x2 bytes remaining. These
  three are the only registers that steer addresses or branches. x3 (saved
  dst), x5..x17 and vector registers carry data. Only caller-saved
  registers are written (no x18, x19+, v8..v15).
-/

set_option linter.unusedSectionVars false

namespace VB64.Arm

variable [A : Alphabet]
open Instr

def tableLo : List Byte := (List.range 64).map fun c =>
  match dec6 (BitVec.ofNat 8 c) with | some v => v.zeroExtend 8 | none => 0xFF

def tableHi : List Byte := (List.range 64).map fun c =>
  match dec6 (BitVec.ofNat 8 (c + 64)) with | some v => v.zeroExtend 8 | none => 0xFF

/-! ## Encode -/

/-- 48 input bytes → 64 output chars. Alphabet in v16..v19, `#63` in v31. -/
def encNeonBody : List Instr :=
  [ ld3 0 1,
    ushr 3 0 2,
    shl 4 0 4, ushr 5 1 4, vorr 4 4 5, vand 4 4 31,
    shl 5 1 2, ushr 6 2 6, vorr 5 5 6, vand 5 5 31,
    vand 6 2 31,
    tbl4 24 16 3, tbl4 25 16 4, tbl4 26 16 5, tbl4 27 16 6,
    st4 24 0,
    subi 2 2 48 ]

/-- Shuffle and shift constants for `encCore` (v20..v23). Output lane
    `4g+k` combines input lanes `idxA` and `idxB` (0xFF gives zero), shifted by
    `sA` and `sB` (negative shifts right). -/
def encShuf : List Byte :=
  let idxA := [0, 0, 1, 2]; let idxB : List Nat := [255, 1, 2, 255]
  let sA : List Byte := [0xFE, 4, 2, 0]; let sB : List Byte := [0, 0xFC, 0xFA, 0]
  let per (f : Nat → Nat → Byte) := (List.range 16).map fun p => f (p / 4) (p % 4)
  per (fun g k => BitVec.ofNat 8 (3 * g + idxA.getD k 0)) ++
  per (fun g k => let b := idxB.getD k 0; BitVec.ofNat 8 (if b = 255 then 255 else 3 * g + b)) ++
  per (fun _ k => sA.getD k 0) ++ per (fun _ k => sB.getD k 0)

/-- Up to 12 input bytes in v0 lanes 0..11 → their characters in v6. -/
def encCore : List Instr :=
  [ tbl4 4 0 20, tbl4 5 0 21, ushl 4 4 22, ushl 5 5 23, vorr 4 4 5, vand 4 4 31, tbl4 6 16 4 ]

/-- 12 input bytes → 16 chars. Reads 16 bytes, so it runs while at least 16 remain. -/
def encVec12 : List Instr :=
  [ ldrq 0 1 ] ++ encCore ++ [ strq 6 0, addi 0 0 16, addi 1 1 12, subi 2 2 12 ]

def encScalarBody : List Instr :=
  [ ldrb 5 1 0, ldrb 6 1 1, ldrb 7 1 2, lsli 6 6 8, lsli 7 7 16, orr 5 5 6, orr 5 5 7, insw 0 5 ] ++
  encCore ++ [ umovw 8 6, strw 8 0 0, addi 0 0 4, addi 1 1 3, subi 2 2 3 ]

def padPair : List Instr := [ movz 7 0x3d3d, lsli 7 7 16, orr 8 8 7 ]

def encTail1 : List Instr :=
  [ ldrb 5 1 0, insw 0 5 ] ++ encCore ++ [ umovw 8 6, andm 8 8 16 ] ++ padPair ++
  [ strw 8 0 0, addi 0 0 4 ]

def encTail2 : List Instr :=
  [ ldrb 5 1 0, ldrb 6 1 1, lsli 6 6 8, orr 5 5 6, insw 0 5 ] ++ encCore ++
  [ umovw 8 6, andm 8 8 24, movz 7 0x3d, lsli 7 7 24, orr 8 8 7, strw 8 0 0, addi 0 0 4 ]

/-- The unpadded tails write 2 or 3 chars. -/
def encTail1Raw : List Instr :=
  [ ldrb 5 1 0, insw 0 5 ] ++ encCore ++ [ umovw 8 6, strh 8 0 0, addi 0 0 2 ]

def encTail2Raw : List Instr :=
  [ ldrb 5 1 0, ldrb 6 1 1, lsli 6 6 8, orr 5 5 6, insw 0 5 ] ++ encCore ++
  [ umovw 8 6, strh 8 0 0, lsri 8 8 16, strb 8 0 2, addi 0 0 3 ]

def encTail (pad : Bool) (r : Nat) : List Instr :=
  match pad, r with
  | true, 1 => encTail1
  | true, _ => encTail2
  | false, 1 => encTail1Raw
  | false, _ => encTail2Raw

def encSetup : List Instr := [addi 3 0 0, vtable 16 4 alphabet, vtable 20 4 encShuf, movi 31 63]

def encodeBody (pad : Bool) : P :=
  .seq (.block encSetup) <|
  .seq (.while (.geu 2 48) (.block encNeonBody)) <|
  .seq (.while (.geu 2 16) (.block encVec12)) <|
  .seq (.while (.geu 2 3) (.block encScalarBody)) <|
  .ite (.eqi 2 1) (.block (encTail pad 1)) (.ite (.eqi 2 2) (.block (encTail pad 2)) (.block []))

def encodeFinal : List Instr := [ sub 0 0 3 ]

def encodeWith (pad : Bool) : P := .seq (encodeBody pad) (.block encodeFinal)
def encode : P := encodeWith true
def encodeRaw : P := encodeWith false

/-! ## Decode -/

/-- Char vector `c` → sextets in `o` (0xFF marks a non-alphabet char below
    128; chars ≥ 128 are flagged by OR-ing `c` itself into v25). -/
def decLane (c o t : Reg) : List Instr :=
  [ tbl4 o 16 c, vsub t c 24, tbx4 o 20 t, vorr 25 25 o, vorr 25 25 c ]

/-- 64 chars → 48 bytes. Tables in v16..v23, `#64` in v24, error flags
    accumulate in bit 7 of v25. -/
def decNeonBody : List Instr :=
  [ ld4 0 1 ] ++
  decLane 0 4 26 ++ decLane 1 5 27 ++ decLane 2 6 28 ++ decLane 3 7 29 ++
  [ shl 0 4 2, ushr 26 5 4, vorr 0 0 26,
    shl 1 5 4, ushr 26 6 2, vorr 1 1 26,
    shl 2 6 6, vorr 2 2 7,
    st3 0 0,
    subi 2 2 64 ]

/-- Classify the char in x5: x7 gets its sextet (or 0), x8 is all ones if it
    is outside the alphabet and 0 otherwise. Temps x9..x11. -/
def decClassify : List Instr :=
  [ movz 7 0, movz 8 0, subi 8 8 1 ] ++
  (runs.flatMap fun (lo, hi, base) =>
    [ subi 9 5 lo, movz 10 hi, sub 10 10 5, orr 11 9 10, asri 11 11 63,
      addi 9 9 base, bic 9 9 11, orr 7 7 9, and 8 8 11 ])

/-- Decode char `k` of the quad at x1 into the group in x17; errors into x6. -/
def decChar (k : Nat) (fix : List Instr := []) : List Instr :=
  [ ldrb 5 1 k ] ++ decClassify ++ fix ++ [ orr 6 6 8, lsli 17 17 6, orr 17 17 7 ]

def storeGroup : List Instr :=
  [ lsri 9 17 16, strb 9 0 0, lsri 9 17 8, strb 9 0 1, strb 17 0 2 ]

def decScalarBody : List Instr :=
  [ movz 17 0 ] ++ decChar 0 ++ decChar 1 ++ decChar 2 ++ decChar 3 ++ storeGroup ++
  [ addi 0 0 3, addi 1 1 4, subi 2 2 4 ]

/-- x11 := all ones unless the char in x5 is `=`. -/
def notPad : List Instr := [ subi 9 5 61, movz 10 61, sub 10 10 5, orr 11 9 10, asri 11 11 63 ]

/-- The final quad. x12 = p3 (all ones if char 3 is `=`), x13 = p2 (chars 2
    and 3 are `=`). Pads decode as zero and are not errors; the bits they
    discard must be zero. -/
def decLast : List Instr :=
  [ ldrb 5 1 3 ] ++ notPad ++ [ movz 12 0, orn 12 12 11 ] ++
  [ ldrb 5 1 2 ] ++ notPad ++ [ bic 13 12 11 ] ++
  [ movz 17 0 ] ++
  decChar 0 ++
  decChar 1 [ addi 14 7 0 ] ++
  decChar 2 [ bic 8 8 13, bic 7 7 13, addi 15 7 0 ] ++
  decChar 3 [ bic 8 8 12, bic 7 7 12 ] ++
  [ andm 9 14 4, and 9 9 13, orr 6 6 9,
    andm 9 15 2, and 9 9 12, orr 6 6 9 ] ++
  storeGroup ++ [ addi 0 0 3 ]

def decTables : List Instr := [vtable 16 4 tableLo, vtable 20 4 tableHi, movi 24 64]

def decMain : P :=
  .seq (.block decTables) <|
  .seq (.while (.geu 2 68) (.block decNeonBody)) <|
  .seq (.while (.geu 2 8) (.block decScalarBody)) <|
  .block decLast

def decSetup : List Instr := [addi 3 0 0, movz 6 0, movz 12 0, movz 13 0, movi 25 0]

def decodeBody : P :=
  .seq (.block decSetup) <|
  .ite (.aligned4 2) (.ite (.eqi 2 0) (.block []) decMain) (.block [movz 6 1])

/-- Branch-free result: length written, minus pads, or all ones on error. -/
def decodeFinal : List Instr :=
  [ ushr 26 25 7, umaxv 26 26, umov 7 26, orr 6 6 7,
    movz 9 0, sub 9 9 6, orr 9 9 6, asri 9 9 63,
    sub 0 0 3, add 0 0 12, add 0 0 13, orr 0 0 9 ]

def decode : P := .seq decodeBody (.block decodeFinal)

/-! ### Without padding

Every full quad is plain, so the loops run to the end and leave 0 to 3 chars. -/

/-- Two chars → one byte. The low 4 bits of the 12-bit group must be zero. -/
def decTwo : List Instr :=
  [ movz 17 0 ] ++ decChar 0 ++ decChar 1 ++
  [ andm 9 17 4, orr 6 6 9, lsri 9 17 4, strb 9 0 0, addi 0 0 1 ]

/-- Three chars → two bytes. The low 2 bits of the 18-bit group must be zero. -/
def decThree : List Instr :=
  [ movz 17 0 ] ++ decChar 0 ++ decChar 1 ++ decChar 2 ++
  [ andm 9 17 2, orr 6 6 9, lsri 9 17 10, strb 9 0 0, lsri 9 17 2, strb 9 0 1, addi 0 0 2 ]

def decodeRawBody : P :=
  .seq (.block decSetup) <|
  .seq (.block decTables) <|
  .seq (.while (.geu 2 64) (.block decNeonBody)) <|
  .seq (.while (.geu 2 4) (.block decScalarBody)) <|
  .ite (.eqi 2 3) (.block decThree) <|
  .ite (.eqi 2 2) (.block decTwo) <|
  .ite (.eqi 2 1) (.block [movz 6 1]) (.block [])

def decodeRaw : P := .seq decodeRawBody (.block decodeFinal)

/-! ## Running under PSTATE.DIT

`vb64_encode_neon_dit` / `vb64_decode_neon_dit` (FEAT_DIT required): read DIT
into x4, turn it on if it was off, run the function, and turn it off again
only if it was off at entry. -/

def ditOn : P := .ite (.eqi 4 0) (.block [ditSet true]) (.block [])
def ditOff : P := .ite (.eqi 4 0) (.block [ditSet false]) (.block [])
def withDit (p : P) : P := .seq (.block [mrsDit 4]) (.seq ditOn (.seq p ditOff))

def encodeDit : P := withDit encode
def decodeDit : P := withDit decode
def encodeRawDit : P := withDit encodeRaw
def decodeRawDit : P := withDit decodeRaw

end VB64.Arm
