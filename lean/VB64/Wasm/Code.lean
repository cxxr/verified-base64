import VB64.Wasm.Isa
import VB64.Alphabet

/-
  WebAssembly implementations (untrusted: everything here is proven correct).

    vb64_encode(dst, src, n), vb64_decode(dst, src, n)          standard, padded
    vb64url_encode(dst, src, n), vb64url_decode(dst, src, n)    URL-safe, unpadded

  r0 dst cursor, r1 src cursor, r2 bytes remaining: the only locals that
  steer addresses or branches. r3 holds the original dst and the other locals
  carry data.

  One vector core does all the work in each direction. Short groups are
  inserted into lane 0 of a vector and go through the same core.
-/

namespace VB64.Wasm
open Instr

variable [A : Alphabet]

def bytes16 (l : List Nat) : List Byte := l.map (BitVec.ofNat 8)
def splat (b : Nat) : List Byte := bytes16 (List.replicate 16 b)
def dwords (d : Nat) : List Byte := bytes16 ((List.range 16).map fun i => (d >>> (8 * (i % 4))) % 256)

/-! ## Encode -/

/-- Three bytes, big-endian, in each 32-bit lane. -/
def encShuf : List Byte := bytes16 [2, 1, 0, 255, 5, 4, 3, 255, 8, 7, 6, 255, 11, 10, 9, 255]
/-- Sextet → char offsets by class: a-z, ten digits, chars 62 and 63, A-Z. -/
def encLut : List Byte :=
  bytes16 [71, 252, 252, 252, 252, 252, 252, 252, 252, 252, 252, (char62 + 194) % 256, (char63 + 193) % 256, 65, 0, 0]

def encConsts : List Instr :=
  [ vconst 6 encShuf, vconst 7 (dwords 0x3f), vconst 8 (dwords 0x3f00), vconst 9 (dwords 0x3f0000),
    vconst 10 (dwords 0x3f000000), vconst 11 (splat 51), vconst 12 (splat 26), vconst 13 (splat 13), vconst 14 encLut ]

/-- Bytes 0..11 of v0 → 16 chars in v1. -/
def encCore : List Instr :=
  [ swizzle 1 0 6,
    wshr 2 1 18, vand 2 2 7, wshr 3 1 4, vand 3 3 8, wshl 4 1 10, vand 4 4 9, wshl 5 1 24, vand 5 5 10,
    vor 1 2 3, vor 1 1 4, vor 1 1 5,
    vsubs 2 1 11, vlt 3 1 12, vand 3 3 13, vor 2 2 3,
    swizzle 3 14 2, vadd 1 1 3 ]

/-- 12 bytes → 16 chars. Reads 16 bytes. -/
def encVecBody : List Instr :=
  [ vload 0 1 0 ] ++ encCore ++ [ vstore 0 0 1, addi 1 1 12, addi 0 0 16, subi 2 2 12 ]

def encLoad1 : List Instr := [ ldb 4 1 0, vins 0 0 4 ]
def encLoad2 : List Instr := [ ldb 4 1 0, ldb 5 1 1, shli 5 5 8, or 4 4 5, vins 0 0 4 ]
def encLoad3 : List Instr := [ ldb 4 1 0, ldb 5 1 1, shli 5 5 8, or 4 4 5, ldb 5 1 2, shli 5 5 16, or 4 4 5, vins 0 0 4 ]

/-- 3 bytes → 4 chars. -/
def encGroupBody : List Instr :=
  encLoad3 ++ encCore ++ [ vext 4 1, st32 0 0 4, addi 1 1 3, addi 0 0 4, subi 2 2 3 ]

/-- What to store for `r` leftover bytes. -/
def encTailFin (pad : Bool) (r : Nat) : List Instr :=
  match pad, r with
  | true, 1 => [ vext 4 1, andi 4 4 0xffff, ori 4 4 0x3d3d0000, st32 0 0 4, addi 0 0 4 ]
  | true, _ => [ vext 4 1, andi 4 4 0xffffff, ori 4 4 0x3d000000, st32 0 0 4, addi 0 0 4 ]
  | false, 1 => [ vext 4 1, st16 0 0 4, addi 0 0 2 ]
  | false, _ => [ vext 4 1, st16 0 0 4, shri 4 4 16, stb 0 2 4, addi 0 0 3 ]

def encTail (pad : Bool) (r : Nat) : List Instr :=
  (if r = 1 then encLoad1 else encLoad2) ++ encCore ++ encTailFin pad r

def encodeBody (pad : Bool) : P :=
  .seq (.block ([ mov 3 0 ] ++ encConsts)) <|
  .seq (.while (.geu 2 16) (.block encVecBody)) <|
  .seq (.while (.geu 2 3) (.block encGroupBody)) <|
  .ite (.eqi 2 1) (.block (encTail pad 1)) (.ite (.eqi 2 2) (.block (encTail pad 2)) (.block []))

def encodeFinal : List Instr := [ sub 0 0 3 ]

def encodeWith (pad : Bool) : P := .seq (encodeBody pad) (.block encodeFinal)
def encode : P := encodeWith true
def encodeRaw : P := encodeWith false

/-! ## Decode -/

/-- A char is outside the alphabet iff its entries here (by low nibble) and in
    `decLutHi` (by high nibble) share a bit. -/
def decLutLo : List Byte :=
  match A with
  | .std => bytes16 [0x15, 0x11, 0x11, 0x11, 0x11, 0x11, 0x11, 0x11, 0x11, 0x11, 0x13, 0x1A, 0x1B, 0x1B, 0x1B, 0x1A]
  | .url => bytes16 [0x15, 0x11, 0x11, 0x11, 0x11, 0x11, 0x11, 0x11, 0x11, 0x11, 0x13, 0x3B, 0x3B, 0x3A, 0x3B, 0x33]
def decLutHi : List Byte :=
  match A with
  | .std => bytes16 [0x10, 0x10, 0x01, 0x02, 0x04, 0x08, 0x04, 0x08, 0x10, 0x10, 0x10, 0x10, 0x10, 0x10, 0x10, 0x10]
  | .url => bytes16 [0x10, 0x10, 0x01, 0x02, 0x04, 0x08, 0x04, 0x20, 0x10, 0x10, 0x10, 0x10, 0x10, 0x10, 0x10, 0x10]
/-- What to add to a char to get its sextet, by the index from `decCompare`. -/
def decLutRoll : List Byte :=
  match A with
  | .std => bytes16 [0, 16, 19, 4, 256 - 65, 256 - 65, 256 - 71, 256 - 71, 0, 0, 0, 0, 0, 0, 0, 0]
  | .url => bytes16 [0, 17, 4, 256 - 65, 256 - 65, 256 - 32, 256 - 71, 256 - 71, 0, 0, 0, 0, 0, 0, 0, 0]
/-- Bytes of three-byte groups held big-endian in 32-bit lanes. -/
def decPack : List Byte := bytes16 [2, 1, 0, 6, 5, 4, 10, 9, 8, 14, 13, 12, 255, 255, 255, 255]

def decConsts : List Instr :=
  [ vconst 6 (splat 0x0f), vconst 7 (dwords 0x3f), vconst 8 (dwords 0x3f00), vconst 9 (dwords 0x3f0000),
    vconst 10 decLutLo, vconst 11 decLutHi, vconst 12 (splat char63), vconst 13 decLutRoll, vconst 14 decPack ]

/-- v3 := -1 for the chars whose high nibble (v1) alone does not pick the right
    entry of `decLutRoll`: `/`, or every char below `_`. -/
def decCompare : List Instr :=
  match A with
  | .std => [ veq 3 0 12 ]
  | .url => [ vlt 3 0 12 ]

/-- 16 chars in v0 → 12 bytes in v0. Bad chars leave nonzero bytes in v5. -/
def decCore : List Instr :=
  [ vshr 1 0 4, vand 2 0 6, swizzle 2 10 2, swizzle 3 11 1, vand 2 2 3, vor 5 5 2 ] ++ decCompare ++
  [ vadd 3 3 1, swizzle 3 13 3, vadd 0 0 3,
    vand 1 0 7, wshl 1 1 18, vand 2 0 8, wshl 2 2 4, vand 3 0 9, wshr 3 3 10, wshr 4 0 24,
    vor 1 1 2, vor 1 1 3, vor 1 1 4, swizzle 0 1 14 ]

def decVecBody : List Instr :=
  [ vload 0 1 0 ] ++ decCore ++ [ vstore64 0 0 0, vstore32 0 8 0, addi 1 1 16, addi 0 0 12, subi 2 2 16 ]

/-- Four chars in r4 → three bytes in r4. The other lanes hold `A`, which is
    never an error. -/
def decQuad : List Instr := [ vins 0 15 4 ] ++ decCore ++ [ vext 4 0 ]

def store3 : List Instr := [ st16 0 0 4, shri 5 4 16, stb 0 2 5 ]

def decGroupBody : List Instr :=
  [ ld32 4 1 0 ] ++ decQuad ++ store3 ++ [ addi 1 1 4, addi 0 0 3, subi 2 2 4 ]

/-- r7 |= byte `k` of r4, if the flag in `f` is set. -/
def checkByte (k : Nat) (f : Reg) : List Instr :=
  [ shri 5 4 (8 * k), andi 5 5 0xff, movi 6 0, sub 6 6 f, and 5 5 6, or 7 7 5 ]

/-- The final quad. r8 = 1 if char 3 is `=` and r9 = 1 if chars 2 and 3 both
    are. Adding 4 turns `=` into `A`, so pads decode as zero. The bits they
    discard end up in the bytes they discard, which must be zero. -/
def decLast : List Instr :=
  [ ldb 5 1 3, eqi 8 5 61, ldb 6 1 2, eqi 9 6 61, and 9 9 8,
    shli 10 8 2, add 5 5 10, shli 4 5 24,
    shli 10 9 2, add 6 6 10, shli 6 6 16, or 4 4 6,
    ldb 5 1 1, shli 5 5 8, or 4 4 5, ldb 5 1 0, or 4 4 5 ] ++
  decQuad ++ checkByte 2 8 ++ checkByte 1 9 ++ store3 ++ [ addi 0 0 3 ]

def decSetup : List Instr := [ mov 3 0, movi 7 0, movi 8 0, movi 9 0, vconst 5 (splat 0), vconst 15 (splat 65) ]
def decBad : List Instr := [ movi 7 1 ]

def decMain : P :=
  .seq (.block decConsts) <|
  .seq (.while (.geu 2 20) (.block decVecBody)) <|
  .seq (.while (.geu 2 8) (.block decGroupBody)) <|
  .block decLast

def decodeBody : P :=
  .seq (.block decSetup) <|
  .ite (.aligned4 2) (.ite (.eqi 2 0) (.block []) decMain) (.block decBad)

/-- Branch-free result: length written, minus pads, or all ones on error. -/
def decodeFinal : List Instr :=
  [ vany 4 5, or 7 7 4, nez 7 7, movi 4 0, sub 7 4 7,
    sub 0 0 3, sub 0 0 8, sub 0 0 9, or 0 0 7 ]

def decode : P := .seq decodeBody (.block decodeFinal)

/-! ### Without padding

Every full quad is plain, so the loops run to the end and leave 0 to 3 chars.
Missing chars are filled with `A`. The unused bits then end up in the first
byte that is not stored, which must be zero. -/

/-- Two chars → one byte. -/
def decTwo : List Instr :=
  [ ldb 4 1 0, ldb 5 1 1, shli 5 5 8, or 4 4 5, ori 4 4 0x41410000 ] ++ decQuad ++
  [ shri 5 4 8, andi 5 5 0xff, or 7 7 5, stb 0 0 4, addi 0 0 1 ]

/-- Three chars → two bytes. -/
def decThree : List Instr :=
  [ ldb 4 1 0, ldb 5 1 1, shli 5 5 8, or 4 4 5, ldb 5 1 2, shli 5 5 16, or 4 4 5, ori 4 4 0x41000000 ] ++ decQuad ++
  [ shri 5 4 16, andi 5 5 0xff, or 7 7 5, st16 0 0 4, addi 0 0 2 ]

def decodeRawBody : P :=
  .seq (.block decSetup) <|
  .seq (.block decConsts) <|
  .seq (.while (.geu 2 16) (.block decVecBody)) <|
  .seq (.while (.geu 2 4) (.block decGroupBody)) <|
  .ite (.eqi 2 3) (.block decThree) <|
  .ite (.eqi 2 2) (.block decTwo) <|
  .ite (.eqi 2 1) (.block decBad) (.block [])

def decodeRaw : P := .seq decodeRawBody (.block decodeFinal)

end VB64.Wasm
