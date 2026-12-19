import VB64.Arm.Code
import VB64.SpecProofs

/-!
# AArch64: constant time and ABI

* `encode_ct`, `decode_ct` and the `Raw` forms: the observation trace (every branch outcome and
  memory address) is a function of x0..x2 (dst, src, n) alone: it does not
  depend on the bytes being encoded or decoded, nor on any other register.
* `encode_abi`, `decode_abi` and the `Raw` forms: x18..x30 (platform register, callee-saved
  registers, frame pointer, link register) and v8..v15 are never written.
-/

namespace VB64.Arm
open Instr

def isPub (r : Reg) : Bool := r.val < 3

def pubOf (s : State) : Reg → BitVec 64 := fun r => if isPub r then s.x r else 0

def okI : Instr → Bool
  | .movz _ _ => true
  | .addi d n _ | .subi d n _ | .lsli d n _ | .lsri d n _ | .asri d n _ | .andm d n _ =>
      !isPub d || isPub n
  | .add d n m | .sub d n m | .and d n m | .orr d n m | .eor d n m | .bic d n m | .orn d n m =>
      !isPub d || (isPub n && isPub m)
  | .ldrb d n _ => isPub n && !isPub d
  | .strb _ n _ | .strh _ n _ | .strw _ n _ => isPub n
  | .ld3 _ n | .ld4 _ n | .st3 _ n | .st4 _ n | .ldrq _ n | .strq _ n => isPub n
  | .umov d _ | .umovw d _ => !isPub d
  | .vtable .. | .movi .. | .ushr .. | .shl .. | .vand .. | .vorr .. | .vsub ..
  | .tbl4 .. | .tbx4 .. | .umaxv .. | .ushl .. | .insw .. => true
  | .mrsDit _ | .ditSet _ => false

def okC : Cond → Bool
  | .geu r _ | .eqi r _ | .aligned4 r => isPub r

def quiet : Instr → Bool
  | .ldrb .. | .strb .. | .strh .. | .strw .. | .ld3 .. | .ld4 .. | .st3 .. | .st4 .. | .ldrq .. | .strq .. => false
  | _ => true

theorem pub_eq {s₁ s₂ : State} (h : pubOf s₁ = pubOf s₂) {r : Reg} (hr : isPub r = true) :
    s₁.x r = s₂.x r := by
  have := congrFun h r; simpa [pubOf, hr] using this

theorem pubOf_setX {s₁ s₂ : State} (h : pubOf s₁ = pubOf s₂) (d : Reg) {v₁ v₂ : BitVec 64}
    (hv : isPub d = true → v₁ = v₂) : pubOf (s₁.setX d v₁) = pubOf (s₂.setX d v₂) := by
  funext r
  simp only [pubOf, State.setX]
  by_cases hr : isPub r = true
  · by_cases hrd : r = d
    · subst hrd; simp [hr, hv hr]
    · simp [hr, hrd, pub_eq h hr]
  · simp [hr]

@[simp] theorem pubOf_setV (s : State) (d : Reg) (v : V) : pubOf (s.setV d v) = pubOf s := rfl

@[simp] theorem pubOf_setVs (s : State) (t : Reg) (vs : List V) : pubOf (s.setVs t vs) = pubOf s := by
  induction vs generalizing s t with
  | nil => rfl
  | cons v vs ih => simp [State.setVs, ih]

@[simp] theorem pubOf_mem (s : State) (m : Mem) : pubOf { s with mem := m } = pubOf s := rfl

theorem okI_sound : ∀ i, okI i = true → ∀ s₁ s₂, pubOf s₁ = pubOf s₂ →
    leak i s₁ = leak i s₂ ∧ pubOf (step i s₁) = pubOf (step i s₂) := by
  intro i hi s₁ s₂ h
  have hx : ∀ r, isPub r = true → s₁.x r = s₂.x r := fun _ hr => pub_eq h hr
  cases i <;> simp only [okI, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true] at hi
  case movz => exact ⟨rfl, pubOf_setX h _ (fun _ => rfl)⟩
  case addi | subi | lsli | lsri | asri | andm | add | sub | and | orr | eor | bic | orn =>
    refine ⟨rfl, pubOf_setX h _ (fun hd => ?_)⟩
    rcases hi with hi | hi
    · simp_all
    · simp_all
  case ldrb d n off =>
    refine ⟨by simp [leak, hx n hi.1], pubOf_setX h _ (fun hd => by simp_all)⟩
  case strb | strh | strw =>
    exact ⟨by simp [leak, hx _ hi], by simp [step, h]⟩
  case ld3 | ld4 =>
    exact ⟨by simp [leak, hx _ hi], pubOf_setX (by simp [h]) _ (fun _ => by simp [hx _ hi])⟩
  case st3 | st4 =>
    refine ⟨by simp [leak, hx _ hi], ?_⟩
    simp only [step, stN]
    exact pubOf_setX (by simp [h]) _ (fun _ => by simp [hx _ hi])
  case umov | umovw => exact ⟨rfl, pubOf_setX h _ (fun hd => by simp_all)⟩
  case ldrq => exact ⟨by simp [leak, hx _ hi], by simp [step, h]⟩
  case strq => exact ⟨by simp [leak, hx _ hi], by simp [step, h]⟩
  case mrsDit | ditSet => exact absurd hi (by decide)
  all_goals exact ⟨rfl, by simp [step, h]⟩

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

theorem pubOf_eq_of {s₁ s₂ : State} (h : ∀ r : Reg, r.val < 3 → s₁.x r = s₂.x r) :
    pubOf s₁ = pubOf s₂ := by
  funext r; by_cases hr : r.val < 3 <;> simp [pubOf, isPub, hr, h]

section
set_option maxRecDepth 100000
variable [Alphabet]

theorem encodeWith_ct (pad : Bool) {s₁ s₂ s₁' s₂' t₁ t₂}
    (e₁ : isa.Exec (encodeWith pad) s₁ s₁' t₁) (e₂ : isa.Exec (encodeWith pad) s₂ s₂' t₂)
    (h : ∀ r : Reg, r.val < 3 → s₁.x r = s₂.x r) : t₁ = t₂ :=
  ctCert.noninterference_final (p := encodeBody pad) (by cases pad <;> decide_alphabet) (by decide) e₁ e₂ (pubOf_eq_of h)

theorem encode_ct {s₁ s₂ s₁' s₂' t₁ t₂}
    (e₁ : isa.Exec encode s₁ s₁' t₁) (e₂ : isa.Exec encode s₂ s₂' t₂)
    (h : ∀ r : Reg, r.val < 3 → s₁.x r = s₂.x r) : t₁ = t₂ := encodeWith_ct true e₁ e₂ h

theorem encodeRaw_ct {s₁ s₂ s₁' s₂' t₁ t₂}
    (e₁ : isa.Exec encodeRaw s₁ s₁' t₁) (e₂ : isa.Exec encodeRaw s₂ s₂' t₂)
    (h : ∀ r : Reg, r.val < 3 → s₁.x r = s₂.x r) : t₁ = t₂ := encodeWith_ct false e₁ e₂ h

theorem decode_ct {s₁ s₂ s₁' s₂' t₁ t₂}
    (e₁ : isa.Exec decode s₁ s₁' t₁) (e₂ : isa.Exec decode s₂ s₂' t₂)
    (h : ∀ r : Reg, r.val < 3 → s₁.x r = s₂.x r) : t₁ = t₂ :=
  ctCert.noninterference_final (p := decodeBody) (by decide_alphabet) (by decide) e₁ e₂ (pubOf_eq_of h)

theorem decodeRaw_ct {s₁ s₂ s₁' s₂' t₁ t₂}
    (e₁ : isa.Exec decodeRaw s₁ s₁' t₁) (e₂ : isa.Exec decodeRaw s₂ s₂' t₂)
    (h : ∀ r : Reg, r.val < 3 → s₁.x r = s₂.x r) : t₁ = t₂ :=
  ctCert.noninterference_final (p := decodeRawBody) (by decide_alphabet) (by decide) e₁ e₂ (pubOf_eq_of h)

end

/-! ## ABI -/

def preserved (s : State) : (Fin 13 → BitVec 64) × (Fin 8 → V) :=
  (fun i => s.x ⟨18 + i.val, by omega⟩, fun i => s.v ⟨8 + i.val, by omega⟩)

def writesX : Instr → Option Reg
  | .movz d _ | .addi d _ _ | .subi d _ _ | .add d _ _ | .sub d _ _ | .and d _ _ | .orr d _ _
  | .eor d _ _ | .bic d _ _ | .orn d _ _ | .lsli d _ _ | .lsri d _ _ | .asri d _ _ | .andm d _ _
  | .ldrb d _ _ | .umov d _ | .umovw d _ | .mrsDit d => some d
  | .ld3 _ n | .ld4 _ n | .st3 _ n | .st4 _ n => some n
  | _ => none

/-- Vector registers written: `k` consecutive registers from `t`. -/
def writesV : Instr → Option (Reg × Nat)
  | .vtable t k _ => some (t, k)
  | .ld3 t _ => some (t, 3)
  | .ld4 t _ => some (t, 4)
  | .movi d _ | .ushr d _ _ | .shl d _ _ | .vand d _ _ | .vorr d _ _ | .vsub d _ _
  | .tbl4 d _ _ | .tbx4 d _ _ | .umaxv d _ | .ldrq d _ | .ushl d _ _ | .insw d _ => some (d, 1)
  | _ => none

def abiOK (i : Instr) : Bool :=
  (match writesX i with | some d => d.val < 18 | none => true) &&
  (match writesV i with
   | some (t, k) => (List.range k).all fun j => let r := (rAdd t j).val; r < 8 || 15 < r
   | none => true)

@[simp] theorem setX_v (s : State) (d : Reg) (val) : (s.setX d val).v = s.v := rfl
@[simp] theorem setV_x (s : State) (d : Reg) (val) : (s.setV d val).x = s.x := rfl
@[simp] theorem setVs_x (s : State) (t : Reg) (vs : List V) : (s.setVs t vs).x = s.x := by
  induction vs generalizing s t with
  | nil => rfl
  | cons v vs ih => simp [State.setVs, ih]

theorem setX_x_ne (s : State) {d r : Reg} (val) (h : r ≠ d) : (s.setX d val).x r = s.x r := by
  simp [State.setX, h]

theorem setV_v_ne (s : State) {d r : Reg} (val) (h : r ≠ d) : (s.setV d val).v r = s.v r := by
  simp [State.setV, h]

theorem setVs_v_of (s : State) (t : Reg) (vs : List V) (r : Reg)
    (h : ∀ j < vs.length, rAdd t j ≠ r) : (s.setVs t vs).v r = s.v r := by
  induction vs generalizing s t with
  | nil => rfl
  | cons v vs ih =>
    simp only [State.setVs]
    rw [ih]
    · apply setV_v_ne; intro hr; apply h 0 (by simp); rw [hr]; simp [rAdd]
    · intro j hj hr; apply h (j + 1) (by simp; omega); rw [← hr]
      simp only [rAdd, Fin.ext_iff, Fin.val_add, Fin.val_ofNat]; omega

theorem step_x_frame (i : Instr) (s : State) (r : Reg) (h : writesX i ≠ some r) :
    (step i s).x r = s.x r := by
  cases i <;> simp only [step, ldN, stN] <;> (try rfl) <;>
    (simp only [writesX, ne_eq, Option.some.injEq] at h; simp [State.setX, Ne.symm h])

theorem step_v_frame (i : Instr) (s : State) (r : Reg)
    (h : ∀ t k, writesV i = some (t, k) → ∀ j < k, rAdd t j ≠ r) : (step i s).v r = s.v r := by
  have h1 : ∀ d, writesV i = some (d, 1) → d ≠ r := fun d hd => by
    have := h d 1 hd 0 (by omega); simpa [rAdd, Fin.ext_iff, Nat.mod_eq_of_lt d.isLt] using this
  cases i <;> simp only [writesV] at h h1 <;> simp only [step, ldN, stN]
  case vtable t k bytes => exact setVs_v_of _ _ _ _ (by simpa using h t k rfl)
  case ld3 t n => simp only [setX_v]; exact setVs_v_of _ _ _ _ (by simpa using h t 3 rfl)
  case ld4 t n => simp only [setX_v]; exact setVs_v_of _ _ _ _ (by simpa using h t 4 rfl)
  all_goals first
    | rfl
    | exact setV_v_ne _ _ (Ne.symm (h1 _ rfl))

theorem abiOK_sound : ∀ i, abiOK i = true → ∀ s, preserved (step i s) = preserved s := by
  intro i hi s
  simp only [abiOK, Bool.and_eq_true] at hi
  simp only [preserved, Prod.mk.injEq]
  constructor <;> funext k
  · apply step_x_frame
    intro hw; rw [hw] at hi; simp at hi; omega
  · apply step_v_frame
    intro t n hw j hj hr
    rw [hw] at hi; simp only [List.all_eq_true, List.mem_range] at hi
    have := hi.2 j hj; rw [hr] at this; simp at this; omega

section
set_option maxRecDepth 100000
variable [Alphabet]

theorem encode_abi {s s' t} (e : isa.Exec encode s s' t) : preserved s' = preserved s :=
  isa.exec_preserves preserved abiOK abiOK_sound (by decide_alphabet) e

theorem encodeRaw_abi {s s' t} (e : isa.Exec encodeRaw s s' t) : preserved s' = preserved s :=
  isa.exec_preserves preserved abiOK abiOK_sound (by decide_alphabet) e

theorem decode_abi {s s' t} (e : isa.Exec decode s s' t) : preserved s' = preserved s :=
  isa.exec_preserves preserved abiOK abiOK_sound (by decide_alphabet) e

theorem decodeRaw_abi {s s' t} (e : isa.Exec decodeRaw s s' t) : preserved s' = preserved s :=
  isa.exec_preserves preserved abiOK abiOK_sound (by decide_alphabet) e

end

end VB64.Arm
