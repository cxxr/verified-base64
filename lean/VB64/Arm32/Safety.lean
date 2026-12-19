import VB64.Arm32.Code
import VB64.SpecProofs

/-!
# ARMv7: constant time and ABI

* `encodeArmv7_ct`, `decodeArmv7_ct` and the `Raw` forms: the observation trace
  (every branch outcome and memory address) is a function of r0..r2 (dst, src, n) alone.
* `encodeArmv7_abi`, `decodeArmv7_abi` and the `Raw` forms: r4..r11, sp (r13),
  lr (r14) and d8..d15 are never written.
-/

namespace VB64.Arm32
open Instr

def isPub (r : CReg) : Bool := r.val < 3

def pubOf (s : State) : CReg → BitVec 32 := fun r => if isPub r then s.r r else 0

def okI : Instr → Bool
  | .addi d n _ | .subi d n _ | .rsbi d n _ | .asri d n _ => !isPub d || isPub n
  | .add d n m | .sub d n m | .orr d n m => !isPub d || (isPub n && isPub m)
  | .vld _ _ n | .vst _ _ n | .vldl _ _ n | .vstl _ _ n => isPub n
  | .vmovs d _ => !isPub d
  | .vmovrr lo hi _ => !isPub lo && !isPub hi
  | .vtable .. | .vmovi .. | .vshr .. | .vshl .. | .vand .. | .vorr .. | .vbic .. | .vsub ..
  | .vceq .. | .vtst .. | .vtbl4 .. | .vtbx4 .. => true

def okC : Cond → Bool
  | .geu r _ | .eqi r _ | .aligned4 r => isPub r

def quiet : Instr → Bool
  | .vld .. | .vst .. | .vldl .. | .vstl .. => false
  | _ => true

theorem pub_eq {s₁ s₂ : State} (h : pubOf s₁ = pubOf s₂) {r : CReg} (hr : isPub r = true) :
    s₁.r r = s₂.r r := by
  have := congrFun h r; simpa [pubOf, hr] using this

theorem pubOf_setR {s₁ s₂ : State} (h : pubOf s₁ = pubOf s₂) (d : CReg) {v₁ v₂ : BitVec 32}
    (hv : isPub d = true → v₁ = v₂) : pubOf (s₁.setR d v₁) = pubOf (s₂.setR d v₂) := by
  funext r
  simp only [pubOf, State.setR]
  by_cases hr : isPub r = true
  · by_cases hrd : r = d
    · subst hrd; simp [hr, hv hr]
    · simp [hr, hrd, pub_eq h hr]
  · simp [hr]

@[simp] theorem pubOf_setD (s : State) (d : DReg) (v : D) : pubOf (s.setD d v) = pubOf s := rfl

@[simp] theorem pubOf_setDs (s : State) (t : DReg) (vs : List D) : pubOf (s.setDs t vs) = pubOf s := by
  induction vs generalizing s t with
  | nil => rfl
  | cons v vs ih => simp [State.setDs, ih]

@[simp] theorem pubOf_mem (s : State) (m : Mem32) : pubOf { s with mem := m } = pubOf s := rfl

theorem okI_sound : ∀ i, okI i = true → ∀ s₁ s₂, pubOf s₁ = pubOf s₂ →
    leak i s₁ = leak i s₂ ∧ pubOf (step i s₁) = pubOf (step i s₂) := by
  intro i hi s₁ s₂ h
  have hx : ∀ r, isPub r = true → s₁.r r = s₂.r r := fun _ hr => pub_eq h hr
  cases i <;> simp only [okI, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true] at hi
  case addi | subi | rsbi | asri | add | sub | orr =>
    refine ⟨rfl, pubOf_setR h _ (fun hd => ?_)⟩
    rcases hi with hi | hi
    · simp_all
    · simp_all
  case vld | vldl =>
    exact ⟨by simp [leak, hx _ hi], pubOf_setR (by simp [h]) _ (fun _ => by simp [hx _ hi])⟩
  case vst | vstl =>
    refine ⟨by simp [leak, hx _ hi], ?_⟩
    simp only [step, stN, stL]
    exact pubOf_setR (by simp [h]) _ (fun _ => by simp [hx _ hi])
  case vmovs => exact ⟨rfl, pubOf_setR h _ (fun hd => by simp_all)⟩
  case vmovrr => exact ⟨rfl, pubOf_setR (pubOf_setR h _ (fun hd => by simp_all)) _ (fun hd => by simp_all)⟩
  all_goals exact ⟨rfl, by simp [step, h]⟩

def ctCert : Isa.CTCert isa where
  Pub := CReg → BitVec 32
  pub := pubOf
  okI := okI
  okC := okC
  hI := okI_sound
  hC := by
    intro c hc s₁ s₂ h
    cases c <;> simp only [okC] at hc <;> simp [test, pub_eq h hc]
  quiet := quiet
  hQ := by intro i hi s; cases i <;> simp_all [quiet, leak]

theorem pubOf_eq_of {s₁ s₂ : State} (h : ∀ r : CReg, r.val < 3 → s₁.r r = s₂.r r) :
    pubOf s₁ = pubOf s₂ := by
  funext r; by_cases hr : r.val < 3 <;> simp [pubOf, isPub, hr, h]

section
set_option maxRecDepth 100000
variable [Alphabet]

theorem encodeWithArmv7_ct (pad : Bool) {s₁ s₂ s₁' s₂' t₁ t₂}
    (e₁ : isa.Exec (encodeWith pad) s₁ s₁' t₁) (e₂ : isa.Exec (encodeWith pad) s₂ s₂' t₂)
    (h : ∀ r : CReg, r.val < 3 → s₁.r r = s₂.r r) : t₁ = t₂ :=
  ctCert.noninterference_final (p := encodeBody pad) (by cases pad <;> decide_alphabet) (by decide) e₁ e₂
    (pubOf_eq_of h)

theorem encodeArmv7_ct {s₁ s₂ s₁' s₂' t₁ t₂}
    (e₁ : isa.Exec encode s₁ s₁' t₁) (e₂ : isa.Exec encode s₂ s₂' t₂)
    (h : ∀ r : CReg, r.val < 3 → s₁.r r = s₂.r r) : t₁ = t₂ := encodeWithArmv7_ct true e₁ e₂ h

theorem encodeRawArmv7_ct {s₁ s₂ s₁' s₂' t₁ t₂}
    (e₁ : isa.Exec encodeRaw s₁ s₁' t₁) (e₂ : isa.Exec encodeRaw s₂ s₂' t₂)
    (h : ∀ r : CReg, r.val < 3 → s₁.r r = s₂.r r) : t₁ = t₂ := encodeWithArmv7_ct false e₁ e₂ h

theorem decodeArmv7_ct {s₁ s₂ s₁' s₂' t₁ t₂}
    (e₁ : isa.Exec decode s₁ s₁' t₁) (e₂ : isa.Exec decode s₂ s₂' t₂)
    (h : ∀ r : CReg, r.val < 3 → s₁.r r = s₂.r r) : t₁ = t₂ :=
  ctCert.noninterference_final (p := decodeBody) (by decide_alphabet) (by decide) e₁ e₂ (pubOf_eq_of h)

theorem decodeRawArmv7_ct {s₁ s₂ s₁' s₂' t₁ t₂}
    (e₁ : isa.Exec decodeRaw s₁ s₁' t₁) (e₂ : isa.Exec decodeRaw s₂ s₂' t₂)
    (h : ∀ r : CReg, r.val < 3 → s₁.r r = s₂.r r) : t₁ = t₂ :=
  ctCert.noninterference_final (p := decodeRawBody) (by decide_alphabet) (by decide) e₁ e₂ (pubOf_eq_of h)

end

/-! ## ABI -/

/-- r4..r11 (callee-saved), sp, lr and d8..d15. -/
def preserved (s : State) : (Fin 8 → BitVec 32) × BitVec 32 × BitVec 32 × (Fin 8 → D) :=
  (fun i => s.r ⟨4 + i.val, by omega⟩, s.r 13, s.r 14, fun i => s.d ⟨8 + i.val, by omega⟩)

/-- Core registers written. -/
def writesR : Instr → List CReg
  | .addi d _ _ | .subi d _ _ | .rsbi d _ _ | .add d _ _ | .sub d _ _ | .orr d _ _ | .asri d _ _
  | .vmovs d _ => [d]
  | .vmovrr lo hi _ => [lo, hi]
  | .vld _ _ n | .vst _ _ n | .vldl _ _ n | .vstl _ _ n => [n]
  | _ => []

/-- NEON registers written: `k` consecutive registers from `t`. -/
def writesD : Instr → Option (DReg × Nat)
  | .vtable t k _ => some (t, k)
  | .vld k t _ => some (t, k)
  | .vldl k t _ => some (t, k)
  | .vmovi d _ | .vshr d _ _ | .vshl d _ _ | .vand d _ _ | .vorr d _ _ | .vbic d _ _ | .vsub d _ _
  | .vceq d _ _ | .vtst d _ _ | .vtbl4 d _ _ | .vtbx4 d _ _ => some (d, 1)
  | _ => none

def abiOK (i : Instr) : Bool :=
  (writesR i).all (fun d => d.val < 4 || d.val == 12) &&
  (match writesD i with
   | some (t, k) => (List.range k).all fun j => let r := (dAdd t j).val; r < 8 || 15 < r
   | none => true)

@[simp] theorem setR_d (s : State) (d : CReg) (val) : (s.setR d val).d = s.d := rfl
@[simp] theorem setD_r (s : State) (d : DReg) (val) : (s.setD d val).r = s.r := rfl
@[simp] theorem setDs_r (s : State) (t : DReg) (vs : List D) : (s.setDs t vs).r = s.r := by
  induction vs generalizing s t with
  | nil => rfl
  | cons v vs ih => simp [State.setDs, ih]

theorem setR_r_ne (s : State) {d r : CReg} (val) (h : r ≠ d) : (s.setR d val).r r = s.r r := by
  simp [State.setR, h]

theorem setD_d_ne (s : State) {d r : DReg} (val) (h : r ≠ d) : (s.setD d val).d r = s.d r := by
  simp [State.setD, h]

theorem setDs_d_of (s : State) (t : DReg) (vs : List D) (r : DReg)
    (h : ∀ j < vs.length, dAdd t j ≠ r) : (s.setDs t vs).d r = s.d r := by
  induction vs generalizing s t with
  | nil => rfl
  | cons v vs ih =>
    simp only [State.setDs]
    rw [ih]
    · apply setD_d_ne; intro hr; apply h 0 (by simp); rw [hr]; simp [dAdd]
    · intro j hj hr; apply h (j + 1) (by simp; omega); rw [← hr]
      simp only [dAdd, Fin.ext_iff, Fin.val_add, Fin.val_ofNat]; omega

theorem step_r_frame (i : Instr) (s : State) (r : CReg) (h : r ∉ writesR i) :
    (step i s).r r = s.r r := by
  cases i <;> simp only [step, ldN, stN, ldL, stL] <;> (try rfl) <;>
    (simp only [writesR, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
     simp [State.setR, h])

theorem step_d_frame (i : Instr) (s : State) (r : DReg)
    (h : ∀ t k, writesD i = some (t, k) → ∀ j < k, dAdd t j ≠ r) : (step i s).d r = s.d r := by
  have h1 : ∀ d, writesD i = some (d, 1) → d ≠ r := fun d hd => by
    have := h d 1 hd 0 (by omega); simpa [dAdd, Fin.ext_iff, Nat.mod_eq_of_lt d.isLt] using this
  cases i <;> simp only [writesD] at h h1 <;> simp only [step, ldN, stN, ldL, stL]
  case vtable t k bytes => exact setDs_d_of _ _ _ _ (by simpa using h t k rfl)
  case vld k t n => simp only [setR_d]; exact setDs_d_of _ _ _ _ (by simpa using h t k rfl)
  case vldl k t n => simp only [setR_d]; exact setDs_d_of _ _ _ _ (by simpa using h t k rfl)
  all_goals first
    | rfl
    | exact setD_d_ne _ _ (Ne.symm (h1 _ rfl))

theorem abiOK_sound : ∀ i, abiOK i = true → ∀ s, preserved (step i s) = preserved s := by
  intro i hi s
  simp only [abiOK, Bool.and_eq_true] at hi
  simp only [preserved, Prod.mk.injEq]
  have hr : ∀ r : CReg, (4 ≤ r.val ∧ r.val < 12) ∨ r = 13 ∨ r = 14 → (step i s).r r = s.r r := by
    intro r hr; apply step_r_frame
    intro hw; have := List.all_eq_true.mp hi.1 _ hw
    rcases hr with hr | rfl | rfl
    · simp at this; omega
    · revert this; decide
    · revert this; decide
  refine ⟨?_, hr 13 (by simp), hr 14 (by simp), ?_⟩
  · funext k; apply hr; left; simp; omega
  · funext k
    apply step_d_frame
    intro t n hw j hj hr
    rw [hw] at hi; simp only [List.all_eq_true, List.mem_range] at hi
    have := hi.2 j hj; rw [hr] at this; simp at this; omega

section
set_option maxRecDepth 100000
variable [Alphabet]

theorem encodeArmv7_abi {s s' t} (e : isa.Exec encode s s' t) : preserved s' = preserved s :=
  isa.exec_preserves preserved abiOK abiOK_sound (by decide_alphabet) e

theorem encodeRawArmv7_abi {s s' t} (e : isa.Exec encodeRaw s s' t) : preserved s' = preserved s :=
  isa.exec_preserves preserved abiOK abiOK_sound (by decide_alphabet) e

theorem decodeArmv7_abi {s s' t} (e : isa.Exec decode s s' t) : preserved s' = preserved s :=
  isa.exec_preserves preserved abiOK abiOK_sound (by decide_alphabet) e

theorem decodeRawArmv7_abi {s s' t} (e : isa.Exec decodeRaw s s' t) : preserved s' = preserved s :=
  isa.exec_preserves preserved abiOK abiOK_sound (by decide_alphabet) e

end

end VB64.Arm32
