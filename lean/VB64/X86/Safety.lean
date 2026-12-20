import VB64.X86.Code
import VB64.SpecProofs

/-!
# x86-64: constant time and ABI

* `*_ct`: the observation trace depends only on rdi, rsi, rdx (dst, src, n).
* `*_abi`: rbx, rsp, rbp and r12..r15 are never written (System V
  callee-saved registers; the stack pointer is untouched, so the return
  address is too, since the stack lies outside the dst region).
-/

namespace VB64.X86
open Instr

def isPub (r : Reg) : Bool := r = 2 || r = 6 || r = 7

def pubOf (s : State) : Reg → BitVec 64 := fun r => if isPub r then s.r r else 0

def okI : Instr → Bool
  | .mov d s => !isPub d || isPub s
  | .add d s | .sub d s | .and d s | .or d s | .xor d s => !isPub d || isPub s
  | .ldb d b _ => isPub b && !isPub d
  | .stb b _ _ | .loadu _ b _ | .storeu b _ _ | .storeq b _ _ | .stored b _ _
  | .vloadx _ b _ | .vinsert _ b _ | .vstore b _ _ | .vstoreq b _ _ | .vstored2 b _ _ => isPub b
  | .pmovmskb d _ => !isPub d
  | _ => true

def okC : Cond → Bool
  | .geu r _ | .eqi r _ | .aligned4 r => isPub r

def quiet : Instr → Bool
  | .ldb .. | .stb .. | .loadu .. | .storeu .. | .storeq .. | .stored .. | .vloadx .. | .vinsert ..
  | .vstore .. | .vstoreq .. | .vstored2 .. => false
  | _ => true

theorem pub_eq {s₁ s₂ : State} (h : pubOf s₁ = pubOf s₂) {r : Reg} (hr : isPub r = true) :
    s₁.r r = s₂.r r := by
  have := congrFun h r; simpa [pubOf, hr] using this

theorem pubOf_setR {s₁ s₂ : State} (h : pubOf s₁ = pubOf s₂) (d : Reg) {v₁ v₂ : BitVec 64}
    (hv : isPub d = true → v₁ = v₂) : pubOf (s₁.setR d v₁) = pubOf (s₂.setR d v₂) := by
  funext r
  simp only [pubOf, State.setR]
  by_cases hr : isPub r = true
  · by_cases hrd : r = d
    · subst hrd; simp [hr, hv hr]
    · simp [hr, hrd, pub_eq h hr]
  · simp [hr]

@[simp] theorem pubOf_setX (s : State) (d : X) (v : V) : pubOf (s.setX d v) = pubOf s := rfl
@[simp] theorem pubOf_mem (s : State) (m : Mem) : pubOf { s with mem := m } = pubOf s := rfl

theorem okI_sound : ∀ i, okI i = true → ∀ s₁ s₂, pubOf s₁ = pubOf s₂ →
    leak i s₁ = leak i s₂ ∧ pubOf (step i s₁) = pubOf (step i s₂) := by
  intro i hi s₁ s₂ h
  have hx : ∀ r, isPub r = true → s₁.r r = s₂.r r := fun _ hr => pub_eq h hr
  cases i <;> simp only [okI, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true] at hi
  case mov | add | sub | and | or | xor =>
    refine ⟨rfl, pubOf_setR h _ (fun hd => ?_)⟩
    rcases hi with hi | hi <;> simp_all
  case movi | not | addi | subi | andi | shli | shri | sari =>
    exact ⟨rfl, pubOf_setR h _ (fun hd => by simp_all)⟩
  case ldb d b off =>
    refine ⟨by simp [leak, hx b hi.1], pubOf_setR h _ (fun hd => by simp_all)⟩
  case stb | loadu | storeu | storeq | stored | vloadx | vinsert | vstore | vstoreq | vstored2 =>
    exact ⟨by simp [leak, hx _ hi], h⟩
  case pmovmskb => exact ⟨rfl, pubOf_setR h _ (fun hd => by simp_all)⟩
  all_goals exact ⟨rfl, h⟩

def ctCert : Isa.CTCert isa where
  Pub := Reg → BitVec 64
  pub := pubOf
  okI := okI
  okC := okC
  hI := okI_sound
  hC := by
    intro c hc s₁ s₂ h
    cases c <;> simp only [okC] at hc <;> simp [isa, test, pub_eq h hc]
  quiet := quiet
  hQ := by intro i hi s; cases i <;> simp_all [quiet, isa, leak]

def pubRegsEq (s₁ s₂ : State) : Prop := s₁.r 2 = s₂.r 2 ∧ s₁.r 6 = s₂.r 6 ∧ s₁.r 7 = s₂.r 7

theorem pubOf_eq_of {s₁ s₂ : State} (h : pubRegsEq s₁ s₂) : pubOf s₁ = pubOf s₂ := by
  obtain ⟨h2, h6, h7⟩ := h
  funext r; simp only [pubOf, isPub]
  by_cases a : r = 2
  · subst a; simp [h2]
  by_cases b : r = 6
  · subst b; simp [h6]
  by_cases c : r = 7
  · subst c; simp [h7]
  simp [a, b, c]

section
set_option maxRecDepth 100000
variable [Alphabet]

theorem encodeSsse3With_ct (pad : Bool) {s₁ s₂ s₁' s₂' t₁ t₂} (e₁ : isa.Exec (encodeSsse3With pad) s₁ s₁' t₁)
    (e₂ : isa.Exec (encodeSsse3With pad) s₂ s₂' t₂) (h : pubRegsEq s₁ s₂) : t₁ = t₂ :=
  ctCert.noninterference_final (by cases pad <;> decide_alphabet) (by decide) e₁ e₂ (pubOf_eq_of h)

theorem encodeSsse3_ct {s₁ s₂ s₁' s₂' t₁ t₂} (e₁ : isa.Exec encodeSsse3 s₁ s₁' t₁)
    (e₂ : isa.Exec encodeSsse3 s₂ s₂' t₂) (h : pubRegsEq s₁ s₂) : t₁ = t₂ := encodeSsse3With_ct true e₁ e₂ h

theorem decodeSsse3_ct {s₁ s₂ s₁' s₂' t₁ t₂} (e₁ : isa.Exec decodeSsse3 s₁ s₁' t₁)
    (e₂ : isa.Exec decodeSsse3 s₂ s₂' t₂) (h : pubRegsEq s₁ s₂) : t₁ = t₂ :=
  ctCert.noninterference_final (by decide_alphabet) (by decide) e₁ e₂ (pubOf_eq_of h)

theorem encodeRawSsse3_ct {s₁ s₂ s₁' s₂' t₁ t₂} (e₁ : isa.Exec encodeRawSsse3 s₁ s₁' t₁)
    (e₂ : isa.Exec encodeRawSsse3 s₂ s₂' t₂) (h : pubRegsEq s₁ s₂) : t₁ = t₂ := encodeSsse3With_ct false e₁ e₂ h

theorem decodeRawSsse3_ct {s₁ s₂ s₁' s₂' t₁ t₂} (e₁ : isa.Exec decodeRawSsse3 s₁ s₁' t₁)
    (e₂ : isa.Exec decodeRawSsse3 s₂ s₂' t₂) (h : pubRegsEq s₁ s₂) : t₁ = t₂ :=
  ctCert.noninterference_final (by decide_alphabet) (by decide) e₁ e₂ (pubOf_eq_of h)

theorem encodeAvx2With_ct (pad : Bool) {s₁ s₂ s₁' s₂' t₁ t₂} (e₁ : isa.Exec (encodeAvx2With pad) s₁ s₁' t₁)
    (e₂ : isa.Exec (encodeAvx2With pad) s₂ s₂' t₂) (h : pubRegsEq s₁ s₂) : t₁ = t₂ :=
  ctCert.noninterference_final (by cases pad <;> decide_alphabet) (by decide) e₁ e₂ (pubOf_eq_of h)

theorem encodeAvx2_ct {s₁ s₂ s₁' s₂' t₁ t₂} (e₁ : isa.Exec encodeAvx2 s₁ s₁' t₁)
    (e₂ : isa.Exec encodeAvx2 s₂ s₂' t₂) (h : pubRegsEq s₁ s₂) : t₁ = t₂ := encodeAvx2With_ct true e₁ e₂ h

theorem decodeAvx2_ct {s₁ s₂ s₁' s₂' t₁ t₂} (e₁ : isa.Exec decodeAvx2 s₁ s₁' t₁)
    (e₂ : isa.Exec decodeAvx2 s₂ s₂' t₂) (h : pubRegsEq s₁ s₂) : t₁ = t₂ :=
  ctCert.noninterference_final (by decide_alphabet) (by decide) e₁ e₂ (pubOf_eq_of h)

theorem encodeRawAvx2_ct {s₁ s₂ s₁' s₂' t₁ t₂} (e₁ : isa.Exec encodeRawAvx2 s₁ s₁' t₁)
    (e₂ : isa.Exec encodeRawAvx2 s₂ s₂' t₂) (h : pubRegsEq s₁ s₂) : t₁ = t₂ := encodeAvx2With_ct false e₁ e₂ h

theorem decodeRawAvx2_ct {s₁ s₂ s₁' s₂' t₁ t₂} (e₁ : isa.Exec decodeRawAvx2 s₁ s₁' t₁)
    (e₂ : isa.Exec decodeRawAvx2 s₂ s₂' t₂) (h : pubRegsEq s₁ s₂) : t₁ = t₂ :=
  ctCert.noninterference_final (by decide_alphabet) (by decide) e₁ e₂ (pubOf_eq_of h)

theorem encodeScalarWith_ct (pad : Bool) {s₁ s₂ s₁' s₂' t₁ t₂} (e₁ : isa.Exec (encodeScalarWith pad) s₁ s₁' t₁)
    (e₂ : isa.Exec (encodeScalarWith pad) s₂ s₂' t₂) (h : pubRegsEq s₁ s₂) : t₁ = t₂ :=
  ctCert.noninterference_final (by cases pad <;> decide_alphabet) (by decide) e₁ e₂ (pubOf_eq_of h)

theorem encodeScalar_ct {s₁ s₂ s₁' s₂' t₁ t₂} (e₁ : isa.Exec encodeScalar s₁ s₁' t₁)
    (e₂ : isa.Exec encodeScalar s₂ s₂' t₂) (h : pubRegsEq s₁ s₂) : t₁ = t₂ := encodeScalarWith_ct true e₁ e₂ h

theorem decodeScalar_ct {s₁ s₂ s₁' s₂' t₁ t₂} (e₁ : isa.Exec decodeScalar s₁ s₁' t₁)
    (e₂ : isa.Exec decodeScalar s₂ s₂' t₂) (h : pubRegsEq s₁ s₂) : t₁ = t₂ :=
  ctCert.noninterference_final (by decide_alphabet) (by decide) e₁ e₂ (pubOf_eq_of h)

theorem encodeRawScalar_ct {s₁ s₂ s₁' s₂' t₁ t₂} (e₁ : isa.Exec encodeRawScalar s₁ s₁' t₁)
    (e₂ : isa.Exec encodeRawScalar s₂ s₂' t₂) (h : pubRegsEq s₁ s₂) : t₁ = t₂ := encodeScalarWith_ct false e₁ e₂ h

theorem decodeRawScalar_ct {s₁ s₂ s₁' s₂' t₁ t₂} (e₁ : isa.Exec decodeRawScalar s₁ s₁' t₁)
    (e₂ : isa.Exec decodeRawScalar s₂ s₂' t₂) (h : pubRegsEq s₁ s₂) : t₁ = t₂ :=
  ctCert.noninterference_final (by decide_alphabet) (by decide) e₁ e₂ (pubOf_eq_of h)

end

/-! ## ABI -/

def calleeSaved (r : Reg) : Bool := r = 3 || r = 4 || r = 5 || 12 ≤ r.val

def preserved (s : State) : Reg → BitVec 64 := fun r => if calleeSaved r then s.r r else 0

def writesR : Instr → Option Reg
  | .mov d _ | .movi d _ | .add d _ | .sub d _ | .and d _ | .or d _ | .xor d _ | .not d
  | .addi d _ | .subi d _ | .andi d _ | .shli d _ | .shri d _ | .sari d _ | .ldb d _ _
  | .pmovmskb d _ => some d
  | _ => none

def abiOK (i : Instr) : Bool :=
  match writesR i with | some d => !calleeSaved d | none => true

theorem step_r_frame (i : Instr) (s : State) (r : Reg) (h : writesR i ≠ some r) :
    (step i s).r r = s.r r := by
  cases i <;> simp only [step] <;> (try rfl) <;>
    (simp only [writesR, ne_eq, Option.some.injEq] at h; simp [State.setR, Ne.symm h])

theorem abiOK_sound : ∀ i, abiOK i = true → ∀ s, preserved (step i s) = preserved s := by
  intro i hi s
  funext r
  simp only [preserved]
  split
  · rename_i hr
    apply step_r_frame
    intro hw; simp only [abiOK, hw] at hi; simp_all
  · rfl

section
set_option maxRecDepth 100000
variable [Alphabet]

theorem encodeSsse3_abi {s s' t} (e : isa.Exec encodeSsse3 s s' t) : preserved s' = preserved s :=
  isa.exec_preserves preserved abiOK abiOK_sound (by decide_alphabet) e
theorem decodeSsse3_abi {s s' t} (e : isa.Exec decodeSsse3 s s' t) : preserved s' = preserved s :=
  isa.exec_preserves preserved abiOK abiOK_sound (by decide_alphabet) e
theorem encodeRawSsse3_abi {s s' t} (e : isa.Exec encodeRawSsse3 s s' t) : preserved s' = preserved s :=
  isa.exec_preserves preserved abiOK abiOK_sound (by decide_alphabet) e
theorem decodeRawSsse3_abi {s s' t} (e : isa.Exec decodeRawSsse3 s s' t) : preserved s' = preserved s :=
  isa.exec_preserves preserved abiOK abiOK_sound (by decide_alphabet) e
theorem encodeAvx2_abi {s s' t} (e : isa.Exec encodeAvx2 s s' t) : preserved s' = preserved s :=
  isa.exec_preserves preserved abiOK abiOK_sound (by decide_alphabet) e
theorem decodeAvx2_abi {s s' t} (e : isa.Exec decodeAvx2 s s' t) : preserved s' = preserved s :=
  isa.exec_preserves preserved abiOK abiOK_sound (by decide_alphabet) e
theorem encodeRawAvx2_abi {s s' t} (e : isa.Exec encodeRawAvx2 s s' t) : preserved s' = preserved s :=
  isa.exec_preserves preserved abiOK abiOK_sound (by decide_alphabet) e
theorem decodeRawAvx2_abi {s s' t} (e : isa.Exec decodeRawAvx2 s s' t) : preserved s' = preserved s :=
  isa.exec_preserves preserved abiOK abiOK_sound (by decide_alphabet) e
theorem encodeScalar_abi {s s' t} (e : isa.Exec encodeScalar s s' t) : preserved s' = preserved s :=
  isa.exec_preserves preserved abiOK abiOK_sound (by decide_alphabet) e
theorem decodeScalar_abi {s s' t} (e : isa.Exec decodeScalar s s' t) : preserved s' = preserved s :=
  isa.exec_preserves preserved abiOK abiOK_sound (by decide_alphabet) e
theorem encodeRawScalar_abi {s s' t} (e : isa.Exec encodeRawScalar s s' t) : preserved s' = preserved s :=
  isa.exec_preserves preserved abiOK abiOK_sound (by decide_alphabet) e
theorem decodeRawScalar_abi {s s' t} (e : isa.Exec decodeRawScalar s s' t) : preserved s' = preserved s :=
  isa.exec_preserves preserved abiOK abiOK_sound (by decide_alphabet) e

end

/-! ## Leaving the AVX state

A nonzero high half on return makes the caller's SSE code slow. -/

def HighZero (s : State) : Prop := ∀ i j, s.y i j = 0

/-- Whether every high half is zero after `i`, given whether it was before. -/
def clears (i : Instr) (before : Bool) : Bool :=
  match i with
  | .vzeroupper => true
  | .v256 .. | .vconst .. | .vinsert .. => false
  | _ => before

theorem clears_sound (i : Instr) (b : Bool) (s : State) (h : b = true → HighZero s)
    (hc : clears i b = true) : HighZero (step i s) := by
  intro r j
  cases i <;> simp only [clears, Bool.false_eq_true] at hc <;> simp only [step] <;>
    first | rfl | exact h hc r j | (split <;> first | rfl | exact h hc r j)

section
set_option maxRecDepth 100000
variable [Alphabet]

theorem encodeAvx2_high {s s' t} (e : isa.Exec encodeAvx2 s s' t) (h : HighZero s) : HighZero s' :=
  isa.exec_flow clears_sound e true (fun _ => h) (by decide_alphabet)
theorem encodeRawAvx2_high {s s' t} (e : isa.Exec encodeRawAvx2 s s' t) (h : HighZero s) : HighZero s' :=
  isa.exec_flow clears_sound e true (fun _ => h) (by decide_alphabet)
theorem decodeAvx2_high {s s' t} (e : isa.Exec decodeAvx2 s s' t) (h : HighZero s) : HighZero s' :=
  isa.exec_flow clears_sound e true (fun _ => h) (by decide_alphabet)
theorem decodeRawAvx2_high {s s' t} (e : isa.Exec decodeRawAvx2 s s' t) (h : HighZero s) : HighZero s' :=
  isa.exec_flow clears_sound e true (fun _ => h) (by decide_alphabet)

end

end VB64.X86
