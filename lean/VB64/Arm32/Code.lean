import VB64.Arm32.Isa

/-
  ARMv7-A NEON implementations (untrusted: everything here is proven correct).

  ABI (AAPCS, hard-float):
    size_t    vb64_encode_armv7_neon(uint8_t *dst, const uint8_t *src, size_t n)
    ptrdiff_t vb64_decode_armv7_neon(uint8_t *dst, const uint8_t *src, size_t n)

  Register roles: r0 dst cursor, r1 src cursor, r2 bytes remaining. These
  three are the only registers that steer addresses or branches. r3 holds
  the original dst and r12 is a temp. Every other step runs in NEON
  registers d0..d7 and d16..d31, so nothing callee-saved (r4..r11, sp, lr,
  d8..d15) is written, and nothing is spilled to the stack.

  Leftover bytes go through the same NEON code as the main loop, one
  structure at a time with single-lane loads and stores (`vld3.8 {d0[0],
  d1[0], d2[0]}` and so on); lanes 1..7 then carry don't-care values.
-/

namespace VB64.Arm32
open Instr

/-! ## Encode -/

/-- Sextet in `s` → char in `o`: two 32-entry lookups over the alphabet in
    d16..d23, with `#32` in d28 and d29 as a temp. -/
def encLook (o s : DReg) : List Instr := [vtbl4 o 16 s, vsub 29 s 28, vtbx4 o 20 29]

/-- Bytes in d0, d1, d2 (lane-wise) → chars in d24..d27. `#63` in d7. -/
def encCompute : List Instr :=
  [ vshr 3 0 2,
    vshl 4 0 4, vshr 5 1 4, vorr 4 4 5, vand 4 4 7,
    vshl 5 1 2, vshr 6 2 6, vorr 5 5 6, vand 5 5 7,
    vand 6 2 7 ] ++
  encLook 24 3 ++ encLook 25 4 ++ encLook 26 5 ++ encLook 27 6

/-- 24 input bytes → 32 output chars. -/
def encNeonBody : List Instr := [vld 3 0 1] ++ encCompute ++ [vst 4 24 0, subi 2 2 24]

/-- 3 input bytes → 4 output chars, in lane 0. -/
def encLaneBody : List Instr := [vldl 3 0 1] ++ encCompute ++ [vstl 4 24 0, subi 2 2 3]

def encTail1 : List Instr :=
  [vmovi 1 0, vmovi 2 0, vldl 1 0 1] ++ encCompute ++ [vmovi 26 61, vmovi 27 61, vstl 4 24 0]

def encTail2 : List Instr :=
  [vmovi 2 0, vldl 2 0 1] ++ encCompute ++ [vmovi 27 61, vstl 4 24 0]

def encSetup : List Instr := [addi 3 0 0, vtable 16 8 alphabet, vmovi 7 63, vmovi 28 32]

def encodeBody : P :=
  .seq (.block encSetup) <|
  .seq (.while (.geu 2 24) (.block encNeonBody)) <|
  .seq (.while (.geu 2 3) (.block encLaneBody)) <|
  .ite (.eqi 2 1) (.block encTail1) (.ite (.eqi 2 2) (.block encTail2) (.block []))

def encodeFinal : List Instr := [sub 0 0 3]

def encode : P := .seq encodeBody (.block encodeFinal)

/-! ## Decode -/

/-- Entry `i` is the sextet of char `i + 43`, or 0xFF if it is not in the
    alphabet. Every alphabet char lies in 43..122. -/
def decTable : List Byte := (List.range 96).map fun i =>
  match dec6 (BitVec.ofNat 8 (i + 43)) with | some v => v.setWidth 8 | none => 0xFF

/-- Char in `c` → sextet in `o`, or 0xFF if `c` is not in the alphabet: three
    32-entry `vtbx` steps over `decTable` (d16..d27) on `c - 43`, starting
    from 0xFF. `#43` in d28, `#32` in d29, d31 is a temp. -/
def decLook (c o : DReg) : List Instr :=
  [vsub 31 c 28, vmovi o 255, vtbx4 o 16 31, vsub 31 31 29, vtbx4 o 20 31, vsub 31 31 29, vtbx4 o 24 31]

/-- Sextets in d4..d7 → bytes in d4..d6. -/
def decPack : List Instr :=
  [ vshr 31 5 4, vshl 4 4 2, vorr 4 4 31,
    vshr 31 6 2, vshl 5 5 4, vorr 5 5 31,
    vshl 6 6 6, vorr 6 6 7 ]

/-- Chars in d0..d3 → bytes in d4..d6; bit 7 of d30 collects errors. -/
def decCompute : List Instr :=
  decLook 0 4 ++ [vorr 30 30 4] ++ decLook 1 5 ++ [vorr 30 30 5] ++
  decLook 2 6 ++ [vorr 30 30 6] ++ decLook 3 7 ++ [vorr 30 30 7] ++ decPack

/-- 32 chars → 24 bytes. -/
def decNeonBody : List Instr := [vld 4 0 1] ++ decCompute ++ [vst 3 4 0, subi 2 2 32]

/-- 4 chars → 3 bytes, in lane 0. -/
def decLaneBody : List Instr := [vldl 4 0 1] ++ decCompute ++ [vstl 3 4 0, subi 2 2 4]

/-- Lanes 1..7 of the char registers hold `A` during the single-lane steps,
    so they never flag an error. -/
def decLaneSetup : List Instr := [vmovi 0 65, vmovi 1 65, vmovi 2 65, vmovi 3 65]

/-- The final quad. d16 = p3 (char 3 is `=`), d17 = p2 (chars 2 and 3 are
    `=`). Pads decode as zero and are not errors; the bits they discard must
    be zero. -/
def decLast : List Instr :=
  [vldl 4 0 1] ++ decLook 0 4 ++ decLook 1 5 ++ decLook 2 6 ++ decLook 3 7 ++
  [ vmovi 28 61, vceq 16 3 28, vceq 17 2 28, vand 17 17 16,
    vbic 7 7 16, vbic 6 6 17,
    vorr 30 30 4, vorr 30 30 5, vorr 30 30 6, vorr 30 30 7,
    vmovi 28 15, vtst 31 5 28, vand 31 31 17, vorr 30 30 31,
    vmovi 28 3, vtst 31 6 28, vand 31 31 16, vorr 30 30 31 ] ++
  decPack ++ [vstl 3 4 0]

def decTables : List Instr := [vtable 16 12 decTable, vmovi 28 43, vmovi 29 32]

def decMain : P :=
  .seq (.block decTables) <|
  .seq (.while (.geu 2 36) (.block decNeonBody)) <|
  .seq (.block decLaneSetup) <|
  .seq (.while (.geu 2 8) (.block decLaneBody)) <|
  .block decLast

def decSetup : List Instr := [addi 3 0 0, vmovi 30 0, vmovi 16 0, vmovi 17 0]

def decodeBody : P :=
  .seq (.block decSetup) <|
  .ite (.aligned4 2) (.ite (.eqi 2 0) (.block []) decMain) (.block [vmovi 30 255])

/-- Branch-free result: length written, minus pads, or all ones on error. -/
def decodeFinal : List Instr :=
  [ vshr 31 30 7, vmovrr 1 12 31, orr 12 12 1,
    rsbi 1 12 0, orr 1 1 12, asri 1 1 31,
    sub 0 0 3, vmovs 12 16, add 0 0 12, vmovs 12 17, add 0 0 12, orr 0 0 1 ]

def decode : P := .seq decodeBody (.block decodeFinal)

end VB64.Arm32
