import VB64.X86_32.Isa
import VB64.X86.Code

/-
  i686 implementations (untrusted: proven correct).

  ABI (cdecl / System V i386): `dst, src, n` on the stack at [esp+4],
  [esp+8], [esp+12]; result in eax; ebx, esi, edi, ebp and esp are
  callee-saved. Every function first loads its arguments into caller-saved
  registers, then pushes ebp, ebx, esi, edi, then (SSSE3 only) pushes its
  constant tables as `push imm32`, so the code needs no PIC base register.

    vb64_encode_i686_ssse3 / vb64_decode_i686_ssse3   SSSE3 fast path + scalar remainder
    vb64_encode_i686       / vb64_decode_i686         integer-only i686 baseline

  The alphabet is a parameter, and `Raw` programs leave out the padding. The
  `vb64url_*` symbols are the raw programs with the URL-safe alphabet.

  edi (dst), esi (src), ebp (n) and esp are the only registers that steer
  addresses or branches. The scalar code keeps data in eax, ecx, edx, ebx.
  The dst start is reloaded from its argument slot for the return value.
-/

set_option linter.unusedSectionVars false

namespace VB64.X86_32
open Instr

variable [A : Alphabet]

def eax : Reg := 0
def ecx : Reg := 1
def edx : Reg := 2
def ebx : Reg := 3
def ebp : Reg := 5
def esi : Reg := 6
def edi : Reg := 7

/-! ## Frame -/

/-- Little-endian dword `i` of a 16-byte table. -/
def dw (l : List Byte) (i : Nat) : BitVec 32 :=
  l.getD (4 * i + 3) 0 ++ l.getD (4 * i + 2) 0 ++ l.getD (4 * i + 1) 0 ++ l.getD (4 * i) 0

/-- Push a 16-byte table so that it lies at the new esp. -/
def pushTbl (l : List Byte) : List Instr := [pushi (dw l 3), pushi (dw l 2), pushi (dw l 1), pushi (dw l 0)]

/-- Load the arguments into caller-saved registers, save the callee-saved ones,
    push the tables (the first one ends up at esp), move the arguments into place. -/
def prologue (tbls : List (List Byte)) : List Instr :=
  [ ld32 eax esp 4, ld32 ecx esp 8, ld32 edx esp 12, push ebp, push ebx, push esi, push edi ] ++
  tbls.reverse.flatMap pushTbl ++ [ mov edi eax, mov esi ecx, mov ebp edx ]

/-- Size of the frame below the incoming esp. -/
def frameSize (tbls : List (List Byte)) : Nat := 16 + 16 * tbls.length

def epilogue (tbls : List (List Byte)) : List Instr :=
  (if tbls.length = 0 then [] else [addi esp (16 * tbls.length)]) ++ [ pop edi, pop esi, pop ebx, pop ebp ]

/-- eax := edi - dst, with dst reloaded from its argument slot. -/
def retLen (tbls : List (List Byte)) : List Instr := [ mov eax edi, ld32 ecx esp (frameSize tbls + 4), sub eax ecx ]

/-! ## Encode -/

def encTbls : List (List Byte) :=
  [ X86.encShuf, X86.dwords 0x0fc0fc00, X86.dwords 0x04000040, X86.dwords 0x003f03f0, X86.dwords 0x01000010,
    X86.splat 51, X86.splat 26, X86.splat 13, X86.encLut ]

/-- Resident constants: shuffle, the two masks and the low multiplier. -/
def encResident : List Instr := [ loadu 4 esp 0, loadu 5 esp 16, loadu 6 esp 48, loadu 7 esp 64 ]

/-- 12 bytes at [esi] (16 read) → 16 chars at [edi]. -/
def encSseBody : List Instr :=
  [ loadu 0 esi 0, pshufb 0 4,
    movdqa 1 0, pand 1 5, loadu 3 esp 32, pmulhuw 1 3,
    pand 0 6, pmullw 0 7, por 0 1,
    movdqa 1 0, loadu 3 esp 80, psubusb 1 3,
    loadu 2 esp 96, pcmpgtb 2 0, loadu 3 esp 112, pand 2 3, por 1 2,
    loadu 2 esp 128, pshufb 2 1, paddb 0 2,
    storeu edi 0 0,
    addi esi 12, addi edi 16, subi ebp 12 ]

/-- Branch-free sextet → char in ecx (temps ebx, edx). -/
def encMap : List Instr :=
  [ xor edx edx,
    movi ebx 25, sub ebx ecx, sari ebx 31, andi ebx 6, add edx ebx,
    movi ebx 51, sub ebx ecx, sari ebx 31, andi ebx 75, sub edx ebx,
    movi ebx 61, sub ebx ecx, sari ebx 31, andi ebx (58 - char62), sub edx ebx,
    movi ebx 62, sub ebx ecx, sari ebx 31, andi ebx (char63 - char62 - 1), add edx ebx,
    add ecx edx, addi ecx 65 ]

/-- Sextet `k` of the 24-bit group in eax, stored as char `k` at edi. -/
def encSextet (k : Nat) : List Instr :=
  [ mov ecx eax, shri ecx (18 - 6 * k), andi ecx 63 ] ++ encMap ++ [ stb edi k ecx ]

def encScalarBody : List Instr :=
  [ ldb eax esi 0, shli eax 16, ldb ecx esi 1, shli ecx 8, or eax ecx, ldb ecx esi 2, or eax ecx ] ++
  encSextet 0 ++ encSextet 1 ++ encSextet 2 ++ encSextet 3 ++
  [ addi edi 4, addi esi 3, subi ebp 3 ]

def encTail1 : List Instr :=
  [ ldb eax esi 0, shli eax 16 ] ++ encSextet 0 ++ encSextet 1 ++
  [ movi ecx 61, stb edi 2 ecx, stb edi 3 ecx, addi edi 4 ]

def encTail2 : List Instr :=
  [ ldb eax esi 0, shli eax 16, ldb ecx esi 1, shli ecx 8, or eax ecx ] ++
  encSextet 0 ++ encSextet 1 ++ encSextet 2 ++ [ movi ecx 61, stb edi 3 ecx, addi edi 4 ]

/-- The unpadded tails write 2 or 3 chars. -/
def encTail1Raw : List Instr :=
  [ ldb eax esi 0, shli eax 16 ] ++ encSextet 0 ++ encSextet 1 ++ [ addi edi 2 ]

def encTail2Raw : List Instr :=
  [ ldb eax esi 0, shli eax 16, ldb ecx esi 1, shli ecx 8, or eax ecx ] ++
  encSextet 0 ++ encSextet 1 ++ encSextet 2 ++ [ addi edi 3 ]

def encTail (pad : Bool) (r : Nat) : List Instr :=
  match pad, r with
  | true, 1 => encTail1
  | true, _ => encTail2
  | false, 1 => encTail1Raw
  | false, _ => encTail2Raw

def encScalarPart (pad : Bool) : P :=
  .seq (.while (.geu ebp 3) (.block encScalarBody)) <|
  .ite (.eqi ebp 1) (.block (encTail pad 1)) (.ite (.eqi ebp 2) (.block (encTail pad 2)) (.block []))

def encodeWith (tbls : List (List Byte)) (main : P) : P :=
  .seq (.block (prologue tbls)) (.seq main (.block (retLen tbls ++ epilogue tbls)))

def encodeSsse3With (pad : Bool) : P :=
  encodeWith encTbls
    (.seq (.block encResident) (.seq (.while (.geu ebp 16) (.block encSseBody)) (encScalarPart pad)))

def encodeSsse3 : P := encodeSsse3With true
def encodeRawSsse3 : P := encodeSsse3With false

def encodeScalarWith (pad : Bool) : P := encodeWith [] (encScalarPart pad)

def encodeScalar : P := encodeScalarWith true
def encodeRawScalar : P := encodeScalarWith false

/-! ## Decode -/

def decTbls : List (List Byte) :=
  [ X86.splat 0x0f, X86.decLutLo, X86.decLutHi, X86.splat X86.decCmp, X86.decLutRoll, X86.words 0x0140,
    X86.dwords 0x00011000, X86.decPack ]

/-- Resident constants: nibble mask, multiply-add constant and pack shuffle; xmm4 accumulates errors. -/
def decResident : List Instr := [ loadu 5 esp 0, loadu 6 esp 80, loadu 7 esp 112, pxor 4 4 ]

/-- xmm2 := index into `decLutRoll`, as `X86.decIndex` computes it: chars in
    xmm0, high nibbles in xmm1, the compare constant at esp + 48. -/
def decIndex : List Instr :=
  match A with
  | .std => [ movdqa 2 0, loadu 3 esp 48, pcmpeqb 2 3, paddb 2 1 ]
  | .url => [ loadu 2 esp 48, pcmpgtb 2 0, paddb 2 1 ]

/-- 16 chars → 12 bytes. Invalid chars leave non-zero bytes in xmm4. -/
def decSseBody : List Instr :=
  [ loadu 0 esi 0,
    movdqa 1 0, psrld 1 4, pand 1 5,
    movdqa 2 0, pand 2 5,
    loadu 3 esp 16, pshufb 3 2,
    loadu 2 esp 32, pshufb 2 1,
    pand 3 2, por 4 3 ] ++ decIndex ++
  [ loadu 3 esp 64, pshufb 3 2,
    paddb 0 3,
    pmaddubsw 0 6, loadu 1 esp 96, pmaddwd 0 1, pshufb 0 7,
    storeq edi 0 0, psrldq 0 8, stored edi 8 0,
    addi esi 16, addi edi 12, subi ebp 16 ]

/-- edx |= 0xFFFF ^ (mask of zero bytes of xmm4): non-zero iff xmm4 is. -/
def decFold : List Instr := [ pxor 0 0, pcmpeqb 0 4, pmovmskb ecx 0, movi ebx 0xFFFF, xor ecx ebx, or edx ecx ]

/-- eax |= the decoding of char `k` if it lies in [lo, hi], and bit 31 of eax
    is set when it does. Reloads the char into ecx; temp ebx. -/
def rngBlk (k lo hi base : Nat) : List Instr :=
  [ ldb ecx esi k, subi ecx lo, movi ebx (BitVec.ofNat 32 (hi - lo)), sub ebx ecx, or ebx ecx, sari ebx 31,
    Instr.not ebx, addi ecx base, and ecx ebx, or eax ecx, andi ebx 0x80000000, or eax ebx ]

/-- Shift the accumulator left by 6 and classify char `k`; bit 31 of eax is
    then set iff the char is in the alphabet. -/
def decCharA (k : Nat) : List Instr :=
  [ shli eax 6 ] ++ runs.flatMap fun (lo, hi, base) => rngBlk k lo hi base

/-- edx |= 1 unless bit 31 of eax is set. -/
def flagErr : List Instr := [ mov ebx eax, Instr.not ebx, shri ebx 31, or edx ebx ]

def decChar (k : Nat) : List Instr := decCharA k ++ flagErr

/-- Store the group in eax as 3 bytes at edi. -/
def decStore : List Instr :=
  [ mov ebx eax, shri ebx 16, stb edi 0 ebx, mov ebx eax, shri ebx 8, stb edi 1 ebx, stb edi 2 eax ]

def decQuad : List Instr := [ xor eax eax ] ++ decChar 0 ++ decChar 1 ++ decChar 2 ++ decChar 3

def decScalarBody : List Instr := decQuad ++ decStore ++ [ addi esi 4, addi edi 3, subi ebp 4 ]

/-- ecx := all ones unless char 3 is `=`. -/
def notPad3 : List Instr := [ ldb ecx esi 3, movi ebx 61, xor ecx ebx, neg ecx, sari ecx 31 ]
/-- ecx := all ones unless chars 2 and 3 are both `=`. -/
def notPad23 : List Instr :=
  [ ldb ecx esi 3, shli ecx 8, ldb ebx esi 2, or ecx ebx, movi ebx 0x3D3D, xor ecx ebx, neg ecx, sari ecx 31 ]

/-- edx |= (eax & mask) when ecx = 0 (pad case); ecx is consumed. -/
def chkZero (mask : Nat) : List Instr := [ Instr.not ecx, mov ebx eax, andi ebx mask, and ebx ecx, or edx ebx ]
/-- Set bit 31 of eax (char accepted) when ecx = 0 (pad case). -/
def acceptPad : List Instr := [ Instr.not ecx, andi ecx 0x80000000, or eax ecx ]

/-- The final quad; ebx gets the number of pads (0, 1 or 2). -/
def decLast : List Instr :=
  [ xor eax eax ] ++ decChar 0 ++ decChar 1 ++
  notPad23 ++ chkZero 15 ++
  decCharA 2 ++ notPad23 ++ acceptPad ++ flagErr ++
  notPad3 ++ chkZero 3 ++
  decCharA 3 ++ notPad3 ++ acceptPad ++ flagErr ++
  decStore ++
  notPad23 ++ [ mov eax ecx ] ++ notPad3 ++ [ mov ebx ecx, add ebx eax, addi ebx 2, addi edi 3 ]

def decBad : List Instr := [ movi edx 1 ]

/-- eax := (edi - dst - pads) | (edx ≠ 0 ? -1 : 0). -/
def decFinal (tbls : List (List Byte)) : List Instr :=
  retLen tbls ++ [ sub eax ebx, mov ecx edx, neg ecx, or ecx edx, sari ecx 31, or eax ecx ]

def decScalarPart : P :=
  .seq (.while (.geu ebp 8) (.block decScalarBody)) (.block decLast)

def decodeWith (tbls : List (List Byte)) (setup : List Instr) (main : P) : P :=
  .seq (.block (prologue tbls ++ [ xor edx edx, xor ebx ebx ] ++ setup))
    (.seq (.ite (.aligned4 ebp) (.ite (.eqi ebp 0) (.block []) main) (.block decBad))
      (.block (decFinal tbls ++ epilogue tbls)))

def decodeSsse3 : P :=
  decodeWith decTbls decResident
    (.seq (.while (.geu ebp 20) (.block decSseBody)) (.seq (.block decFold) decScalarPart))

def decodeScalar : P := decodeWith [] [] decScalarPart

/-! ### Without padding

Every full quad is plain, so the loops run to the end and leave 0 to 3 chars. -/

/-- edx |= the bits of the group in eax that `mask` selects, which must be zero. -/
def chkLow (mask : Nat) : List Instr := [ mov ebx eax, andi ebx mask, or edx ebx ]

/-- Two chars → one byte. The low 4 bits of the 12-bit group must be zero. -/
def decTwo : List Instr :=
  [ xor eax eax ] ++ decChar 0 ++ decChar 1 ++ chkLow 15 ++
  [ shri eax 4, stb edi 0 eax, addi edi 1 ]

/-- Three chars → two bytes. The low 2 bits of the 18-bit group must be zero. -/
def decThree : List Instr :=
  [ xor eax eax ] ++ decChar 0 ++ decChar 1 ++ decChar 2 ++ chkLow 3 ++
  [ mov ebx eax, shri ebx 10, stb edi 0 ebx, shri eax 2, stb edi 1 eax, addi edi 2 ]

/-- There are no pads for `decFinal` to subtract. -/
def noPads : List Instr := [ xor ebx ebx ]

def decRawPart : P :=
  .seq (.while (.geu ebp 4) (.block decScalarBody)) <|
  .seq (.ite (.eqi ebp 3) (.block decThree) <|
    .ite (.eqi ebp 2) (.block decTwo) <|
    .ite (.eqi ebp 1) (.block decBad) (.block []))
  (.block noPads)

def decodeRawWith (tbls : List (List Byte)) (setup : List Instr) (main : P) : P :=
  .seq (.block (prologue tbls ++ [ xor edx edx ] ++ setup))
    (.seq main (.block (decFinal tbls ++ epilogue tbls)))

def decodeRawSsse3 : P :=
  decodeRawWith decTbls decResident
    (.seq (.while (.geu ebp 16) (.block decSseBody)) (.seq (.block decFold) decRawPart))

def decodeRawScalar : P := decodeRawWith [] [] decRawPart

end VB64.X86_32
