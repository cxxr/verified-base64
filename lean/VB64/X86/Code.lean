import VB64.X86.Isa

/-
  x86-64 implementations (untrusted: proven correct).

  ABI (System V): rdi dst, rsi src, rdx n, result in rax.
    vb64_encode_ssse3 / vb64_decode_ssse3  SSSE3 fast path + scalar remainder
    vb64_encode_x64   / vb64_decode_x64    baseline x86-64 (SSE2 only)
    vb64_encode_avx2  / vb64_decode_avx2   AVX2 fast path, then the SSSE3 loop and scalar remainder

  rdi, rsi, rdx and r8 (saved dst) are the only registers that steer
  addresses or branches. Data lives in rax, rcx, r9, r10, r11 and xmm0..15.
  No callee-saved register is written and the stack is never touched.
-/

namespace VB64.X86
open Instr

def rax : Reg := 0
def rcx : Reg := 1
def rdx : Reg := 2
def rsi : Reg := 6
def rdi : Reg := 7
def r8 : Reg := 8
def r9 : Reg := 9
def r10 : Reg := 10
def r11 : Reg := 11

def bytes16 (l : List Nat) : List Byte := l.map (BitVec.ofNat 8)
def dwords (d : Nat) : List Byte := bytes16 ((List.range 16).map fun i => (d >>> (8 * (i % 4))) % 256)
def words (w : Nat) : List Byte := bytes16 ((List.range 16).map fun i => (w >>> (8 * (i % 2))) % 256)
def splat (b : Nat) : List Byte := bytes16 (List.replicate 16 b)

/-! ## Encode -/

def encShuf : List Byte := bytes16 [1, 0, 2, 1, 4, 3, 5, 4, 7, 6, 8, 7, 10, 9, 11, 10]
def encLut : List Byte := bytes16 [71, 252, 252, 252, 252, 252, 252, 252, 252, 252, 252, 237, 240, 65, 0, 0]

def encConsts : List Instr :=
  [ xconst 7 encShuf, xconst 8 (dwords 0x0fc0fc00), xconst 9 (dwords 0x04000040),
    xconst 10 (dwords 0x003f03f0), xconst 11 (dwords 0x01000010),
    xconst 12 (splat 51), xconst 13 (splat 26), xconst 14 (splat 13), xconst 15 encLut ]

/-- 12 bytes at `[rsi + off]` (16 read) → 16 chars at `[rdi + 4*off/3]`. -/
def encSse (off : Nat) (a b c : X) : List Instr :=
  [ loadu a rsi off, pshufb a 7,
    movdqa b a, pand b 8, pmulhuw b 9,
    pand a 10, pmullw a 11, por a b,
    movdqa b a, psubusb b 12,
    movdqa c 13, pcmpgtb c a, pand c 14, por b c,
    movdqa c 15, pshufb c b, paddb a c,
    storeu rdi (off / 3 * 4) a ]

def encSseBody : List Instr :=
  encSse 0 0 1 2 ++ encSse 12 3 4 5 ++ [ addi rsi 24, addi rdi 32, subi rdx 24 ]

/-- Branch-free sextet → char in rcx (temps r10, r11). -/
def encMap : List Instr :=
  [ xor r11 r11,
    movi r10 25, sub r10 rcx, sari r10 63, andi r10 6, add r11 r10,
    movi r10 51, sub r10 rcx, sari r10 63, andi r10 75, sub r11 r10,
    movi r10 61, sub r10 rcx, sari r10 63, andi r10 15, sub r11 r10,
    movi r10 62, sub r10 rcx, sari r10 63, andi r10 3, add r11 r10,
    add rcx r11, addi rcx 65 ]

/-- Sextet `k` of the 24-bit group in rax, stored as char `k` at rdi. -/
def encSextet (k : Nat) : List Instr :=
  [ mov rcx rax, shri rcx (18 - 6 * k), andi rcx 63 ] ++ encMap ++ [ stb rdi k rcx ]

def encScalarBody : List Instr :=
  [ ldb rax rsi 0, shli rax 16, ldb rcx rsi 1, shli rcx 8, or rax rcx, ldb rcx rsi 2, or rax rcx ] ++
  encSextet 0 ++ encSextet 1 ++ encSextet 2 ++ encSextet 3 ++
  [ addi rdi 4, addi rsi 3, subi rdx 3 ]

def encTail1 : List Instr :=
  [ ldb rax rsi 0, shli rax 16 ] ++ encSextet 0 ++ encSextet 1 ++
  [ movi rcx 61, stb rdi 2 rcx, stb rdi 3 rcx, addi rdi 4 ]

def encTail2 : List Instr :=
  [ ldb rax rsi 0, shli rax 16, ldb rcx rsi 1, shli rcx 8, or rax rcx ] ++
  encSextet 0 ++ encSextet 1 ++ encSextet 2 ++ [ movi rcx 61, stb rdi 3 rcx, addi rdi 4 ]

def encScalarPart : P :=
  .seq (.while (.geu rdx 3) (.block encScalarBody)) <|
  .ite (.eqi rdx 1) (.block encTail1) (.ite (.eqi rdx 2) (.block encTail2) (.block []))

def encodeFinal : List Instr := [ mov rax rdi, sub rax r8 ]

def encodeSsse3 : P :=
  .seq (.seq (.block ([mov r8 rdi] ++ encConsts)) <|
        .seq (.while (.geu rdx 28) (.block encSseBody)) encScalarPart)
       (.block encodeFinal)

/-! ## AVX2 encode -/

/-- 24 bytes at `[rsi + off]` (28 read, as two 16-byte halves) → 32 chars. -/
def encAvx (off : Nat) (a b c : X) : List Instr :=
  [ vloadx a rsi off, vinsert a rsi (off + 12),
    v256 .pshufb a 7,
    v256 .movdqa b a, v256 .pand b 8, v256 .pmulhuw b 9,
    v256 .pand a 10, v256 .pmullw a 11, v256 .por a b,
    v256 .movdqa b a, v256 .psubusb b 12,
    v256 .movdqa c 13, v256 .pcmpgtb c a, v256 .pand c 14, v256 .por b c,
    v256 .movdqa c 15, v256 .pshufb c b, v256 .paddb a c,
    vstore rdi (off / 3 * 4) a ]

def encAvxBody : List Instr :=
  encAvx 0 0 1 2 ++ encAvx 24 3 4 5 ++ [ addi rsi 48, addi rdi 64, subi rdx 48 ]

def encAvxConsts : List Instr :=
  [ vconst 7 encShuf, vconst 8 (dwords 0x0fc0fc00), vconst 9 (dwords 0x04000040),
    vconst 10 (dwords 0x003f03f0), vconst 11 (dwords 0x01000010),
    vconst 12 (splat 51), vconst 13 (splat 26), vconst 14 (splat 13), vconst 15 encLut ]

def encodeAvx2 : P :=
  .seq (.seq (.block ([mov r8 rdi] ++ encAvxConsts)) <|
        .seq (.while (.geu rdx 52) (.block encAvxBody)) <|
        .seq (.block [vzeroupper]) <|
        .seq (.while (.geu rdx 28) (.block encSseBody)) encScalarPart)
       (.block encodeFinal)

def encodeScalar : P :=
  .seq (.seq (.block [mov r8 rdi]) encScalarPart) (.block encodeFinal)

/-! ## Decode -/

def decLutLo : List Byte :=
  bytes16 [0x15, 0x11, 0x11, 0x11, 0x11, 0x11, 0x11, 0x11, 0x11, 0x11, 0x13, 0x1A, 0x1B, 0x1B, 0x1B, 0x1A]
def decLutHi : List Byte :=
  bytes16 [0x10, 0x10, 0x01, 0x02, 0x04, 0x08, 0x04, 0x08, 0x10, 0x10, 0x10, 0x10, 0x10, 0x10, 0x10, 0x10]
def decLutRoll : List Byte :=
  bytes16 [0, 16, 19, 4, 256 - 65, 256 - 65, 256 - 71, 256 - 71, 0, 0, 0, 0, 0, 0, 0, 0]
def decPack : List Byte :=
  bytes16 [2, 1, 0, 6, 5, 4, 10, 9, 8, 14, 13, 12, 0x80, 0x80, 0x80, 0x80]

def decConsts : List Instr :=
  [ xconst 7 (splat 0x0f), xconst 8 decLutLo, xconst 9 decLutHi, xconst 10 (splat 0x2f),
    xconst 11 decLutRoll, xconst 12 (words 0x0140), xconst 13 (dwords 0x00011000),
    xconst 14 decPack ]

/-- 16 chars → 12 bytes. Invalid chars leave non-zero bytes in xmm6. -/
def decSseBody : List Instr :=
  [ loadu 0 rsi 0,
    movdqa 1 0, psrld 1 4, pand 1 7,
    movdqa 2 0, pand 2 7,
    movdqa 3 8, pshufb 3 2,
    movdqa 4 9, pshufb 4 1,
    pand 3 4, por 6 3,
    movdqa 4 0, pcmpeqb 4 10, paddb 4 1,
    movdqa 5 11, pshufb 5 4,
    paddb 0 5,
    pmaddubsw 0 12, pmaddwd 0 13, pshufb 0 14,
    storeq rdi 0 0, psrldq 0 8, stored rdi 8 0,
    addi rsi 16, addi rdi 12, subi rdx 16 ]

def flagBit : Nat := 2 ^ 40

/-- Shift the accumulator in rax left by 6 and decode char `k` of the quad at
    rsi into its low 6 bits; bit 40 is set if the char is outside the
    alphabet. Temps rcx, r10, r11. -/
def decChar (k : Nat) : List Instr :=
  [ shli rax 6, ldb rcx rsi k ] ++
  ([(65, 90, 0), (97, 122, 26), (48, 57, 52), (43, 43, 62), (47, 47, 63)].flatMap fun (lo, hi, base) =>
    [ mov r10 rcx, subi r10 lo,
      movi r11 (BitVec.ofNat 64 hi), sub r11 rcx, or r11 r10, sari r11 63, not r11,
      addi r10 base, and r10 r11, or rax r10,
      shri r11 63, shli r11 40, or rax r11 ]) ++
  [ movi r10 (BitVec.ofNat 64 flagBit), xor rax r10 ]

/-- Store the group in rax as 3 bytes at rdi and merge its error flags into xmm6. -/
def decStore : List Instr :=
  [ mov r10 rax, shri r10 16, stb rdi 0 r10, mov r10 rax, shri r10 8, stb rdi 1 r10,
    stb rdi 2 rax, shri rax 24, movq 5 rax, por 6 5 ]

def decScalarBody : List Instr :=
  [ xor rax rax ] ++ decChar 0 ++ decChar 1 ++ decChar 2 ++ decChar 3 ++ decStore ++
  [ addi rsi 4, addi rdi 3, subi rdx 4 ]

/-- r11 := 1 if the char in rcx is not `=`, else 0. -/
def isNotPad : List Instr :=
  [ mov r10 rcx, subi r10 61, movi r11 61, sub r11 rcx, or r11 r10, shri r11 63 ]

/-- r11 := all ones if the pad count in r9 is at least `k` (k ∈ {1, 2}). -/
def padMask (k : Nat) : List Instr := [ movi r11 (BitVec.ofNat 64 (k - 1)), sub r11 r9, sari r11 63 ]

/-- Zero char's sextet and clear its error flag when it is a pad. -/
def clearIfPad (k : Nat) : List Instr :=
  padMask k ++ [ movi r10 (BitVec.ofNat 64 (flagBit + 63)), and r10 r11, not r10, and rax r10 ]

/-- Error unless the low `bits` bits of the last sextet are zero, when the pad count ≥ k. -/
def checkZeroIfPad (k bits : Nat) : List Instr :=
  [ mov r10 rax, andi r10 (2 ^ bits - 1) ] ++ padMask k ++ [ and r10 r11, movq 5 r10, por 6 5 ]

/-- The final quad: r9 gets the number of pads (0, 1 or 2). -/
def decLast : List Instr :=
  [ ldb rcx rsi 3 ] ++ isNotPad ++ [ movi r9 1, sub r9 r11 ] ++
  [ ldb rcx rsi 2 ] ++ isNotPad ++ [ movi r10 1, sub r10 r11, and r10 r9, add r9 r10 ] ++
  [ xor rax rax ] ++
  decChar 0 ++
  decChar 1 ++ checkZeroIfPad 2 4 ++
  decChar 2 ++ clearIfPad 2 ++ checkZeroIfPad 1 2 ++
  decChar 3 ++ clearIfPad 1 ++
  decStore ++ [ addi rdi 3 ]

def decSetup : List Instr := [ mov r8 rdi, pxor 6 6, xor r9 r9 ]

def decBad : List Instr := [ movi rax 1, movq 5 rax, por 6 5 ]

def decodeFinal : List Instr :=
  [ pxor 5 5, pcmpeqb 5 6, pmovmskb rax 5, movi rcx 0xFFFF, xor rax rcx,
    movi rcx 0, sub rcx rax, or rcx rax, sari rcx 63,
    mov rax rdi, sub rax r8, sub rax r9, or rax rcx ]

def decScalarPart : P :=
  .seq (.while (.geu rdx 8) (.block decScalarBody)) (.block decLast)

def decodeWith (main : P) : P :=
  .seq (.seq (.block decSetup)
    (.ite (.aligned4 rdx) (.ite (.eqi rdx 0) (.block []) main) (.block decBad)))
    (.block decodeFinal)

def decodeSsse3 : P :=
  decodeWith (.seq (.block decConsts) (.seq (.while (.geu rdx 20) (.block decSseBody)) decScalarPart))

def decodeScalar : P := decodeWith decScalarPart

/-! ## AVX2 decode -/

def decAvxConsts : List Instr :=
  [ vconst 7 (splat 0x0f), vconst 8 decLutLo, vconst 9 decLutHi, vconst 10 (splat 0x2f),
    vconst 11 decLutRoll, vconst 12 (words 0x0140), vconst 13 (dwords 0x00011000),
    vconst 14 decPack, v256 .pxor 6 6 ]

/-- 32 chars → 24 bytes; `decSseBody` on each 128-bit half. -/
def decAvxBody : List Instr :=
  [ vloadx 0 rsi 0, vinsert 0 rsi 16,
    v256 .movdqa 1 0, v256 (.psrld 4) 1 1, v256 .pand 1 7,
    v256 .movdqa 2 0, v256 .pand 2 7,
    v256 .movdqa 3 8, v256 .pshufb 3 2,
    v256 .movdqa 4 9, v256 .pshufb 4 1,
    v256 .pand 3 4, v256 .por 6 3,
    v256 .movdqa 4 0, v256 .pcmpeqb 4 10, v256 .paddb 4 1,
    v256 .movdqa 5 11, v256 .pshufb 5 4,
    v256 .paddb 0 5,
    v256 .pmaddubsw 0 12, v256 .pmaddwd 0 13, v256 .pshufb 0 14,
    vextract 1 0, vstoreq rdi 0 0, vstored2 rdi 8 0, vstoreq rdi 12 1, vstored2 rdi 20 1,
    addi rsi 32, addi rdi 24, subi rdx 32 ]

/-- Fold the high half of the error flags into xmm6 and leave the AVX state. -/
def decAvxFold : List Instr := [ vextract 5 6, vzeroupper, por 6 5 ]

def decodeAvx2 : P :=
  decodeWith (.seq (.block decAvxConsts) <|
    .seq (.while (.geu rdx 36) (.block decAvxBody)) <|
    .seq (.block decAvxFold) <|
    .seq (.while (.geu rdx 20) (.block decSseBody)) decScalarPart)

end VB64.X86
