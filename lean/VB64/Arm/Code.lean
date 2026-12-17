import VB64.Arm.Isa

/-
  AArch64 implementations (untrusted: everything here is proven correct).

  ABI (AAPCS64):
    size_t    vb64_encode_neon(uint8_t *dst, const uint8_t *src, size_t n)
    ptrdiff_t vb64_decode_neon(uint8_t *dst, const uint8_t *src, size_t n)

  Register roles: x0 dst cursor, x1 src cursor, x2 bytes remaining, x3 saved
  dst, x4 `n mod 4`. These five are the only registers that steer addresses
  or branches. x5..x17 and vector registers carry data. Only caller-saved
  registers are written (no x18, x19+, v8..v15).
-/

namespace VB64.Arm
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

/-- Branch-free sextet → character in `c`, using temp `t` and constants in
    x9..x16 (25, 51, 61, 62, 6, 75, 15, 3). -/
def encMap (c v t : Reg) : List Instr :=
  [ addi c v 65,
    sub t 9 v, asri t t 63, and t t 13, add c c t,
    sub t 10 v, asri t t 63, and t t 14, sub c c t,
    sub t 11 v, asri t t 63, and t t 15, sub c c t,
    sub t 12 v, asri t t 63, and t t 16, add c c t ]

def encConsts : List Instr :=
  [ movz 9 25, movz 10 51, movz 11 61, movz 12 62, movz 13 6, movz 14 75, movz 15 15, movz 16 3 ]

/-- Sextet `k` (0 = most significant) of the 24-bit group in x5, as a char in
    byte `k` of x8 (x8 must start at zero). -/
def encSextet (k : Nat) : List Instr :=
  [ lsri 6 5 (18 - 6 * k), andm 6 6 6 ] ++ encMap 7 6 17 ++ [ lsli 7 7 (8 * k), orr 8 8 7 ]

def encScalarBody : List Instr :=
  [ ldrb 5 1 0, ldrb 6 1 1, ldrb 7 1 2,
    lsli 5 5 16, lsli 6 6 8, orr 5 5 6, orr 5 5 7,
    movz 8 0 ] ++ encSextet 0 ++ encSextet 1 ++ encSextet 2 ++ encSextet 3 ++
  [ strw 8 0 0, addi 0 0 4, addi 1 1 3, subi 2 2 3 ]

def padPair : List Instr := [ movz 7 0x3d3d, lsli 7 7 16, orr 8 8 7 ]

def encTail1 : List Instr :=
  [ ldrb 5 1 0, lsli 5 5 16, movz 8 0 ] ++ encSextet 0 ++ encSextet 1 ++ padPair ++
  [ strw 8 0 0, addi 0 0 4 ]

def encTail2 : List Instr :=
  [ ldrb 5 1 0, ldrb 6 1 1, lsli 5 5 16, lsli 6 6 8, orr 5 5 6, movz 8 0 ] ++
  encSextet 0 ++ encSextet 1 ++ encSextet 2 ++
  [ movz 7 0x3d, lsli 7 7 24, orr 8 8 7, strw 8 0 0, addi 0 0 4 ]

def encodeBody : P :=
  .seq (.block ([addi 3 0 0, vtable 16 4 alphabet, movi 31 63] ++ encConsts)) <|
  .seq (.while (.geu 2 48) (.block encNeonBody)) <|
  .seq (.while (.geu 2 3) (.block encScalarBody)) <|
  .ite (.eqi 2 1) (.block encTail1) (.ite (.eqi 2 2) (.block encTail2) (.block []))

def encodeFinal : List Instr := [ sub 0 0 3 ]

def encode : P := .seq encodeBody (.block encodeFinal)

/-! ## Decode -/

/-- Char vector `c` → sextets in `o` (0xFF marks a non-alphabet char below
    128; chars ≥ 128 are flagged by OR-ing `c` itself into v25). -/
def decLane (c o t : Reg) : List Instr :=
  [ tbl4 o 16 c, vsub t c 24, tbx4 o 20 t, vorr 25 25 o, vorr 25 25 c ]

/-- 64 chars → 48 bytes. Tables in v16..v23, `#64` in v24, error flags
    accumulate in bit 7 of v25. -/
def decNeonBody : List Instr :=
  [ ld4 0 1 ] ++
  decLane 0 4 8 ++ decLane 1 5 9 ++ decLane 2 6 10 ++ decLane 3 7 11 ++
  [ shl 12 4 2, ushr 13 5 4, vorr 12 12 13,
    shl 13 5 4, ushr 14 6 2, vorr 13 13 14,
    shl 14 6 6, vorr 14 14 7,
    st3 12 0,
    subi 2 2 64 ]

/-- Classify the char in x5: x7 gets its sextet (or 0), x8 is all ones if it
    is outside the alphabet and 0 otherwise. Temps x9..x11. -/
def decClassify : List Instr :=
  [ movz 7 0, movz 8 0, subi 8 8 1 ] ++
  ([(65, 90, 0), (97, 122, 26), (48, 57, 52), (43, 43, 62), (47, 47, 63)].flatMap fun (lo, hi, base) =>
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

def decMain : P :=
  .seq (.block [vtable 16 4 tableLo, vtable 20 4 tableHi, movi 24 64]) <|
  .seq (.while (.geu 2 68) (.block decNeonBody)) <|
  .seq (.while (.geu 2 8) (.block decScalarBody)) <|
  .block decLast

def decodeBody : P :=
  .seq (.block [addi 3 0 0, andm 4 2 2, movz 6 0, movz 12 0, movz 13 0, movi 25 0]) <|
  .ite (.eqi 4 0) (.ite (.eqi 2 0) (.block []) decMain) (.block [movz 6 1])

/-- Branch-free result: length written, minus pads, or all ones on error. -/
def decodeFinal : List Instr :=
  [ ushr 26 25 7, umaxv 26 26, umov 7 26, orr 6 6 7,
    movz 9 0, sub 9 9 6, orr 9 9 6, asri 9 9 63,
    sub 0 0 3, add 0 0 12, add 0 0 13, orr 0 0 9 ]

def decode : P := .seq decodeBody (.block decodeFinal)

end VB64.Arm
