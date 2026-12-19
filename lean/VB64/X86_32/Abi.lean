import VB64.X86_32.DecodeRaw

/-! # i686: callee-saved registers

The i686 functions push ebx, esi, edi, ebp and pop them back, so unlike the
x86-64 and AArch64 code they do write callee-saved registers. Restoring them
depends on memory: the frame must not be overwritten through dst. So the
theorems here hold under the same caller obligations as the correctness
theorems; they follow from those theorems and determinism of `Exec`. -/

set_option linter.all false

namespace VB64.X86_32

variable [A : Alphabet]

export VB64.Isa (exec_det of_terminates)

/-- `vb64_encode_i686_ssse3` restores ebx, esi, edi, ebp and esp, and so does every other routine. -/
theorem encodeSsse3_abi {s s' t} (hp : EncPre32 true encTbls s) (e : isa.Exec encodeSsse3 s s' t) :
    preserved s' = preserved s :=
  (of_terminates (encodeSsse3_correct s hp) e).2.2
theorem encodeRawSsse3_abi {s s' t} (hp : EncPre32 false encTbls s) (e : isa.Exec encodeRawSsse3 s s' t) :
    preserved s' = preserved s :=
  (of_terminates (encodeRawSsse3_correct s hp) e).2.2
theorem encodeScalar_abi {s s' t} (hp : EncPre32 true [] s) (e : isa.Exec encodeScalar s s' t) :
    preserved s' = preserved s :=
  (of_terminates (encodeScalar_correct s hp) e).2.2
theorem encodeRawScalar_abi {s s' t} (hp : EncPre32 false [] s) (e : isa.Exec encodeRawScalar s s' t) :
    preserved s' = preserved s :=
  (of_terminates (encodeRawScalar_correct s hp) e).2.2
theorem decodeSsse3_abi {s s' t} (hp : DecPre32 true decTbls s) (e : isa.Exec decodeSsse3 s s' t) :
    preserved s' = preserved s :=
  (of_terminates (decodeSsse3_correct s hp) e).2
theorem decodeRawSsse3_abi {s s' t} (hp : DecPre32 false decTbls s) (e : isa.Exec decodeRawSsse3 s s' t) :
    preserved s' = preserved s :=
  (of_terminates (decodeRawSsse3_correct s hp) e).2
theorem decodeScalar_abi {s s' t} (hp : DecPre32 true [] s) (e : isa.Exec decodeScalar s s' t) :
    preserved s' = preserved s :=
  (of_terminates (decodeScalar_correct s hp) e).2
theorem decodeRawScalar_abi {s s' t} (hp : DecPre32 false [] s) (e : isa.Exec decodeRawScalar s s' t) :
    preserved s' = preserved s :=
  (of_terminates (decodeRawScalar_correct s hp) e).2

end VB64.X86_32
