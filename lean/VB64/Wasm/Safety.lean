import VB64.Wasm.Code
import VB64.SpecProofs

/-!
# WebAssembly: constant time

`*_ct`: the observation trace (every branch outcome and memory address) is a
function of the three parameters (dst, src, n) alone.

This is a statement about the module. An engine compiles it to machine code
again, and nothing here constrains that code. There is no ABI theorem because
locals are private to a call.
-/

namespace VB64.Wasm
open Instr

def isPub (r : Reg) : Bool := r.val < 3

def pubOf (s : State) : Reg → BitVec 32 := fun r => if isPub r then s.r r else 0

def okI : Instr → Bool
  | .movi .. => true
  | .mov d n | .addi d n _ | .subi d n _ | .andi d n _ | .ori d n _ | .shli d n _ | .shri d n _
  | .eqi d n _ | .nez d n => !isPub d || isPub n
  | .add d n m | .sub d n m | .and d n m | .or d n m => !isPub d || (isPub n && isPub m)
  | .ldb d b _ | .ld32 d b _ => isPub b && !isPub d
  | .stb b _ _ | .st16 b _ _ | .st32 b _ _ | .vload _ b _ | .vstore b _ _ | .vstore64 b _ _
  | .vstore32 b _ _ => isPub b
  | .vext d _ | .vany d _ => !isPub d
  | .vconst .. | .swizzle .. | .vand .. | .vor .. | .vadd .. | .vsubs .. | .veq .. | .vlt ..
  | .vshr .. | .wshl .. | .wshr .. | .vins .. => true

def okC : Cond → Bool
  | .geu r _ | .eqi r _ | .aligned4 r => isPub r

def quiet : Instr → Bool
  | .ldb .. | .ld32 .. | .stb .. | .st16 .. | .st32 .. | .vload .. | .vstore .. | .vstore64 .. | .vstore32 .. => false
  | _ => true

theorem pub_eq {s₁ s₂ : State} (h : pubOf s₁ = pubOf s₂) {r : Reg} (hr : isPub r = true) :
    s₁.r r = s₂.r r := by
  have := congrFun h r; simpa [pubOf, hr] using this

theorem pubOf_setR {s₁ s₂ : State} (h : pubOf s₁ = pubOf s₂) (d : Reg) {v₁ v₂ : BitVec 32}
    (hv : isPub d = true → v₁ = v₂) : pubOf (s₁.setR d v₁) = pubOf (s₂.setR d v₂) := by
  funext r
  simp only [pubOf, State.setR]
  by_cases hr : isPub r = true
  · by_cases hrd : r = d
    · subst hrd; simp [hr, hv hr]
    · simp [hr, hrd, pub_eq h hr]
  · simp [hr]

theorem okI_sound : ∀ i, okI i = true → ∀ s₁ s₂, pubOf s₁ = pubOf s₂ →
    leak i s₁ = leak i s₂ ∧ pubOf (step i s₁) = pubOf (step i s₂) := by
  intro i hi s₁ s₂ h
  have hx : ∀ r, isPub r = true → s₁.r r = s₂.r r := fun _ hr => pub_eq h hr
  cases i <;> simp only [okI, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true] at hi
  case movi => exact ⟨rfl, pubOf_setR h _ (fun _ => rfl)⟩
  case mov | addi | subi | andi | ori | shli | shri | eqi | nez | add | sub | and | or =>
    refine ⟨rfl, pubOf_setR h _ (fun hd => ?_)⟩
    rcases hi with hi | hi <;> simp_all
  case ldb | ld32 =>
    exact ⟨by simp [leak, ea, hx _ hi.1], pubOf_setR h _ (fun hd => by simp_all)⟩
  case stb | st16 | st32 | vload | vstore | vstore64 | vstore32 =>
    exact ⟨by simp [leak, ea, hx _ hi], h⟩
  case vext | vany => exact ⟨rfl, pubOf_setR h _ (fun hd => by simp_all)⟩
  all_goals exact ⟨rfl, h⟩

def ctCert : Isa.CTCert isa where
  Pub := Reg → BitVec 32
  pub := pubOf
  okI := okI
  okC := okC
  hI := okI_sound
  hC := by
    intro c hc s₁ s₂ h
    cases c <;> simp only [okC] at hc <;> simp [test, pub_eq h hc]
  quiet := quiet
  hQ := by intro i hi s; cases i <;> simp_all [quiet, leak]

theorem pubOf_eq_of {s₁ s₂ : State} (h : ∀ r : Reg, r.val < 3 → s₁.r r = s₂.r r) :
    pubOf s₁ = pubOf s₂ := by
  funext r; by_cases hr : r.val < 3 <;> simp [pubOf, isPub, hr, h]

section
set_option maxRecDepth 100000
variable [Alphabet]

theorem encodeWith_ct (pad : Bool) {s₁ s₂ s₁' s₂' t₁ t₂}
    (e₁ : isa.Exec (encodeWith pad) s₁ s₁' t₁) (e₂ : isa.Exec (encodeWith pad) s₂ s₂' t₂)
    (h : ∀ r : Reg, r.val < 3 → s₁.r r = s₂.r r) : t₁ = t₂ :=
  ctCert.noninterference_final (p := encodeBody pad) (by cases pad <;> decide_alphabet) (by decide) e₁ e₂ (pubOf_eq_of h)

theorem encode_ct {s₁ s₂ s₁' s₂' t₁ t₂}
    (e₁ : isa.Exec encode s₁ s₁' t₁) (e₂ : isa.Exec encode s₂ s₂' t₂)
    (h : ∀ r : Reg, r.val < 3 → s₁.r r = s₂.r r) : t₁ = t₂ := encodeWith_ct true e₁ e₂ h

theorem encodeRaw_ct {s₁ s₂ s₁' s₂' t₁ t₂}
    (e₁ : isa.Exec encodeRaw s₁ s₁' t₁) (e₂ : isa.Exec encodeRaw s₂ s₂' t₂)
    (h : ∀ r : Reg, r.val < 3 → s₁.r r = s₂.r r) : t₁ = t₂ := encodeWith_ct false e₁ e₂ h

theorem decode_ct {s₁ s₂ s₁' s₂' t₁ t₂}
    (e₁ : isa.Exec decode s₁ s₁' t₁) (e₂ : isa.Exec decode s₂ s₂' t₂)
    (h : ∀ r : Reg, r.val < 3 → s₁.r r = s₂.r r) : t₁ = t₂ :=
  ctCert.noninterference_final (p := decodeBody) (by decide_alphabet) (by decide) e₁ e₂ (pubOf_eq_of h)

theorem decodeRaw_ct {s₁ s₂ s₁' s₂' t₁ t₂}
    (e₁ : isa.Exec decodeRaw s₁ s₁' t₁) (e₂ : isa.Exec decodeRaw s₂ s₂' t₂)
    (h : ∀ r : Reg, r.val < 3 → s₁.r r = s₂.r r) : t₁ = t₂ :=
  ctCert.noninterference_final (p := decodeRawBody) (by decide_alphabet) (by decide) e₁ e₂ (pubOf_eq_of h)

end

end VB64.Wasm
