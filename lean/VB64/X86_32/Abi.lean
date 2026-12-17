import VB64.X86_32.DecodeMain

/-! # i686: callee-saved registers

The i686 functions push ebx, esi, edi, ebp and pop them back, so unlike the
x86-64 and AArch64 code they do write callee-saved registers. Restoring them
depends on memory: the frame must not be overwritten through dst. So the
theorems here hold under the same caller obligations as the correctness
theorems; they follow from those theorems and determinism of `Exec`. -/

set_option linter.all false

namespace VB64.X86_32

theorem exec_det {M : Isa} {p : Prog M.Instr M.Cond} {s s₁ s₂ : M.State} {t₁ t₂ : List Obs}
    (h₁ : M.Exec p s s₁ t₁) (h₂ : M.Exec p s s₂ t₂) : s₁ = s₂ := by
  induction h₁ generalizing s₂ t₂ with
  | block => cases h₂; rfl
  | seq _ _ ih1 ih2 =>
    cases h₂ with
    | seq f1 f2 => cases ih1 f1; exact ih2 f2
  | iteT hc _ ih =>
    cases h₂ with
    | iteT _ f => exact ih f
    | iteF hc' _ => rw [hc] at hc'; cases hc'
  | iteF hc _ ih =>
    cases h₂ with
    | iteT hc' _ => rw [hc] at hc'; cases hc'
    | iteF _ f => exact ih f
  | whileF hc =>
    cases h₂ with
    | whileF _ => rfl
    | whileT hc' _ _ => rw [hc] at hc'; cases hc'
  | whileT hc _ _ ih1 ih2 =>
    cases h₂ with
    | whileF hc' => rw [hc] at hc'; cases hc'
    | whileT _ f1 f2 => cases ih1 f1; exact ih2 f2

theorem of_terminates {M : Isa} {p : Prog M.Instr M.Cond} {s s' : M.State} {t : List Obs} {Q : M.State → Prop}
    (h : M.Terminates p s Q) (e : M.Exec p s s' t) : Q s' := by
  obtain ⟨s'', t'', e', q⟩ := h
  rw [exec_det e e']; exact q

/-- `vb64_encode_i686_ssse3` restores ebx, esi, edi, ebp and esp. -/
theorem encodeSsse3_abi {s s' t} (hp : EncPre32 encTbls s) (e : isa.Exec encodeSsse3 s s' t) :
    preserved s' = preserved s :=
  (of_terminates (encodeSsse3_correct s hp) e).2.2
theorem encodeScalar_abi {s s' t} (hp : EncPre32 [] s) (e : isa.Exec encodeScalar s s' t) :
    preserved s' = preserved s :=
  (of_terminates (encodeScalar_correct s hp) e).2.2
theorem decodeSsse3_abi {s s' t} (hp : DecPre32 decTbls s) (e : isa.Exec decodeSsse3 s s' t) :
    preserved s' = preserved s :=
  (of_terminates (decodeSsse3_correct s hp) e).2
theorem decodeScalar_abi {s s' t} (hp : DecPre32 [] s) (e : isa.Exec decodeScalar s s' t) :
    preserved s' = preserved s :=
  (of_terminates (decodeScalar_correct s hp) e).2

end VB64.X86_32
