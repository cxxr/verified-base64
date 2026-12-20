/-
  ISA-independent structured programs (TRUSTED: the semantics of `Exec`).

  A program is straight-line blocks composed with `seq`, `ite` and `while`.
  Each ISA supplies a state, instructions, branch conditions, a step function
  and a leakage function. `Exec p s s' t` says that running `p` from `s`
  terminates in `s'` and the attacker observes `t`: every branch outcome and
  the base addresses reported by the ISA. Exec uses total memory. Termination
  alone says nothing about bounds. See Access.lean for checked execution.
-/

namespace VB64

inductive Obs
  | branch (b : Bool)
  | addr (a : BitVec 64)
  deriving DecidableEq, Repr

structure Isa where
  State : Type
  Instr : Type
  Cond : Type
  step : Instr → State → State
  leak : Instr → State → List Obs
  test : Cond → State → Bool

inductive Prog (I C : Type) where
  | block : List I → Prog I C
  | seq : Prog I C → Prog I C → Prog I C
  | ite : C → Prog I C → Prog I C → Prog I C
  | while : C → Prog I C → Prog I C

namespace Isa
variable (M : Isa)

def runBlock : List M.Instr → M.State → M.State
  | [], s => s
  | i :: is, s => runBlock is (M.step i s)

def blockLeak : List M.Instr → M.State → List Obs
  | [], _ => []
  | i :: is, s => M.leak i s ++ blockLeak is (M.step i s)

theorem runBlock_append (a b : List M.Instr) (s : M.State) :
    M.runBlock (a ++ b) s = M.runBlock b (M.runBlock a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons i a ih => exact ih _

inductive Exec : Prog M.Instr M.Cond → M.State → M.State → List Obs → Prop
  | block {is s} : Exec (.block is) s (M.runBlock is s) (M.blockLeak is s)
  | seq {p q s s₁ s₂ t₁ t₂} :
      Exec p s s₁ t₁ → Exec q s₁ s₂ t₂ → Exec (.seq p q) s s₂ (t₁ ++ t₂)
  | iteT {c p q s s' t} :
      M.test c s = true → Exec p s s' t → Exec (.ite c p q) s s' (.branch true :: t)
  | iteF {c p q s s' t} :
      M.test c s = false → Exec q s s' t → Exec (.ite c p q) s s' (.branch false :: t)
  | whileF {c b s} : M.test c s = false → Exec (.while c b) s s [.branch false]
  | whileT {c b s s₁ s₂ t₁ t₂} :
      M.test c s = true → Exec b s s₁ t₁ → Exec (.while c b) s₁ s₂ t₂ →
      Exec (.while c b) s s₂ (.branch true :: (t₁ ++ t₂))

/-! ## Hoare-style rules used by the proofs (untrusted, proven) -/

def Terminates (p : Prog M.Instr M.Cond) (s : M.State) (Q : M.State → Prop) : Prop :=
  ∃ s' t, M.Exec p s s' t ∧ Q s'

variable {M}

theorem block_rule {is : List M.Instr} {s : M.State} {Q : M.State → Prop}
    (h : Q (M.runBlock is s)) : M.Terminates (.block is) s Q :=
  ⟨_, _, .block, h⟩

theorem seq_rule {p q : Prog M.Instr M.Cond} {s : M.State} {Q : M.State → Prop}
    (R : M.State → Prop) (hp : M.Terminates p s R) (hq : ∀ s, R s → M.Terminates q s Q) :
    M.Terminates (.seq p q) s Q := by
  obtain ⟨s₁, t₁, e₁, r₁⟩ := hp
  obtain ⟨s₂, t₂, e₂, r₂⟩ := hq s₁ r₁
  exact ⟨s₂, _, .seq e₁ e₂, r₂⟩

theorem ite_rule {c} {p q : Prog M.Instr M.Cond} {s : M.State} {Q : M.State → Prop}
    (hp : M.test c s = true → M.Terminates p s Q)
    (hq : M.test c s = false → M.Terminates q s Q) : M.Terminates (.ite c p q) s Q := by
  cases h : M.test c s
  · obtain ⟨s', t, e, r⟩ := hq h; exact ⟨s', _, .iteF h e, r⟩
  · obtain ⟨s', t, e, r⟩ := hp h; exact ⟨s', _, .iteT h e, r⟩

/-- Loop rule with an iteration counter `k` bounded by `N`. -/
theorem while_rule {c} {b : Prog M.Instr M.Cond} (Inv : Nat → M.State → Prop) (N : Nat)
    (hbound : ∀ k s, Inv k s → M.test c s = true → k < N)
    (hbody : ∀ k s, Inv k s → M.test c s = true → M.Terminates b s (Inv (k + 1))) :
    ∀ k s, Inv k s →
      M.Terminates (.while c b) s (fun s' => ∃ k', Inv k' s' ∧ M.test c s' = false) := by
  intro k
  induction h : N - k generalizing k with
  | zero =>
    intro s hs
    cases ht : M.test c s
    · exact ⟨s, _, .whileF ht, k, hs, ht⟩
    · have := hbound k s hs ht; omega
  | succ m ih =>
    intro s hs
    cases ht : M.test c s
    · exact ⟨s, _, .whileF ht, k, hs, ht⟩
    · obtain ⟨s₁, t₁, e₁, h₁⟩ := hbody k s hs ht
      obtain ⟨s₂, t₂, e₂, h₂⟩ := ih (k + 1) (by omega) s₁ h₁
      exact ⟨s₂, _, .whileT ht e₁ e₂, h₂⟩

theorem Terminates.mono {p : Prog M.Instr M.Cond} {s : M.State} {Q R : M.State → Prop}
    (h : M.Terminates p s Q) (hQR : ∀ s, Q s → R s) : M.Terminates p s R := by
  obtain ⟨s', t, e, q⟩ := h; exact ⟨s', t, e, hQR _ q⟩

/-! ## Constant time

A certificate names a projection `pub` of the state that the attacker may
depend on (pointers and lengths). Instructions accepted by `okI` must leak
only a function of `pub` and keep `pub` a function of `pub`; conditions
accepted by `okC` must depend only on `pub`. Then whole programs leak only a
function of the public projection of their initial state. -/

structure CTCert (M : Isa) where
  Pub : Type
  pub : M.State → Pub
  okI : M.Instr → Bool
  okC : M.Cond → Bool
  hI : ∀ i, okI i = true → ∀ s₁ s₂, pub s₁ = pub s₂ →
        M.leak i s₁ = M.leak i s₂ ∧ pub (M.step i s₁) = pub (M.step i s₂)
  hC : ∀ c, okC c = true → ∀ s₁ s₂, pub s₁ = pub s₂ → M.test c s₁ = M.test c s₂
  /-- Instructions that never touch memory (allowed after the last access). -/
  quiet : M.Instr → Bool
  hQ : ∀ i, quiet i = true → ∀ s, M.leak i s = []

namespace CTCert
variable (K : CTCert M)

def progOK : Prog M.Instr M.Cond → Bool
  | .block is => is.all K.okI
  | .seq p q => progOK p && progOK q
  | .ite c p q => K.okC c && progOK p && progOK q
  | .while c b => K.okC c && progOK b

theorem block_ct : ∀ (is : List M.Instr), is.all K.okI = true → ∀ s₁ s₂, K.pub s₁ = K.pub s₂ →
    M.blockLeak is s₁ = M.blockLeak is s₂ ∧ K.pub (M.runBlock is s₁) = K.pub (M.runBlock is s₂)
  | [], _, _, _, h => ⟨rfl, h⟩
  | i :: is, hok, s₁, s₂, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hok
    obtain ⟨hl, hp⟩ := K.hI i hok.1 s₁ s₂ h
    obtain ⟨hl', hp'⟩ := block_ct is hok.2 _ _ hp
    exact ⟨by simp [blockLeak, hl, hl'], hp'⟩

/-- Noninterference: two runs from states with the same public projection
    produce identical observation traces. -/
theorem noninterference {p : Prog M.Instr M.Cond} (hok : K.progOK p = true)
    {s₁ s₁' t₁} (e₁ : M.Exec p s₁ s₁' t₁) :
    ∀ {s₂ s₂' t₂}, M.Exec p s₂ s₂' t₂ → K.pub s₁ = K.pub s₂ → t₁ = t₂ ∧ K.pub s₁' = K.pub s₂' := by
  induction e₁ with
  | block =>
    intro s₂ s₂' t₂ e₂ h; cases e₂
    exact K.block_ct _ (by simpa [progOK] using hok) _ _ h
  | seq _ _ ih₁ ih₂ =>
    intro s₂ s₂' t₂ e₂ h; cases e₂ with
    | seq e₁' e₂' =>
      simp only [progOK, Bool.and_eq_true] at hok
      obtain ⟨ht₁, hp₁⟩ := ih₁ hok.1 e₁' h
      obtain ⟨ht₂, hp₂⟩ := ih₂ hok.2 e₂' hp₁
      exact ⟨by rw [ht₁, ht₂], hp₂⟩
  | iteT hc _ ih =>
    intro s₂ s₂' t₂ e₂ h
    simp only [progOK, Bool.and_eq_true] at hok
    have := K.hC _ hok.1.1 _ _ h
    cases e₂ with
    | iteT _ e => obtain ⟨ht, hp⟩ := ih hok.1.2 e h; exact ⟨by rw [ht], hp⟩
    | iteF hc' _ => rw [hc] at this; rw [hc'] at this; cases this
  | iteF hc _ ih =>
    intro s₂ s₂' t₂ e₂ h
    simp only [progOK, Bool.and_eq_true] at hok
    have := K.hC _ hok.1.1 _ _ h
    cases e₂ with
    | iteF _ e => obtain ⟨ht, hp⟩ := ih hok.2 e h; exact ⟨by rw [ht], hp⟩
    | iteT hc' _ => rw [hc] at this; rw [hc'] at this; cases this
  | whileF hc =>
    intro s₂ s₂' t₂ e₂ h
    simp only [progOK, Bool.and_eq_true] at hok
    have := K.hC _ hok.1 _ _ h
    cases e₂ with
    | whileF _ => exact ⟨rfl, h⟩
    | whileT hc' _ _ => rw [hc] at this; rw [hc'] at this; cases this
  | whileT hc _ _ ihb ihw =>
    intro s₂ s₂' t₂ e₂ h
    have hok' := hok
    simp only [progOK, Bool.and_eq_true] at hok
    have := K.hC _ hok.1 _ _ h
    cases e₂ with
    | whileF hc' => rw [hc] at this; rw [hc'] at this; cases this
    | whileT _ eb ew =>
      obtain ⟨ht₁, hp₁⟩ := ihb hok.2 eb h
      obtain ⟨ht₂, hp₂⟩ := ihw hok' ew hp₁
      exact ⟨by rw [ht₁, ht₂], hp₂⟩

theorem blockLeak_quiet : ∀ (is : List M.Instr), is.all K.quiet = true → ∀ s, M.blockLeak is s = []
  | [], _, _ => rfl
  | i :: is, h, s => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp [blockLeak, K.hQ i h.1, blockLeak_quiet is h.2]

/-- Noninterference for a program followed by a memory-free epilogue (which
    may compute a data-dependent return value). -/
theorem noninterference_final {p : Prog M.Instr M.Cond} {fin : List M.Instr}
    (hok : K.progOK p = true) (hq : fin.all K.quiet = true)
    {s₁ s₁' t₁ s₂ s₂' t₂} (e₁ : M.Exec (.seq p (.block fin)) s₁ s₁' t₁)
    (e₂ : M.Exec (.seq p (.block fin)) s₂ s₂' t₂) (h : K.pub s₁ = K.pub s₂) : t₁ = t₂ := by
  cases e₁ with | seq a b => cases e₂ with | seq c d =>
  cases b; cases d
  rw [K.blockLeak_quiet _ hq, K.blockLeak_quiet _ hq, (K.noninterference hok a c h).1]

end CTCert

/-! ## Invariants preserved by every instruction (e.g. callee-saved registers) -/

def progAll (f : M.Instr → Bool) : Prog M.Instr M.Cond → Bool
  | .block is => is.all f
  | .seq p q => progAll f p && progAll f q
  | .ite _ p q => progAll f p && progAll f q
  | .while _ b => progAll f b

theorem runBlock_preserves {α} (g : M.State → α) (f : M.Instr → Bool)
    (hf : ∀ i, f i = true → ∀ s, g (M.step i s) = g s) :
    ∀ (is : List M.Instr), is.all f = true → ∀ s, g (M.runBlock is s) = g s
  | [], _, _ => rfl
  | i :: is, h, s => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp only [runBlock]; rw [runBlock_preserves g f hf is h.2, hf i h.1]

theorem exec_preserves {α} (g : M.State → α) (f : M.Instr → Bool)
    (hf : ∀ i, f i = true → ∀ s, g (M.step i s) = g s) {p : Prog M.Instr M.Cond}
    (hp : progAll f p = true) {s s' t} (e : M.Exec p s s' t) : g s' = g s := by
  induction e with
  | block => exact runBlock_preserves g f hf _ (by simpa [progAll] using hp) _
  | seq _ _ ih₁ ih₂ =>
    simp only [progAll, Bool.and_eq_true] at hp; rw [ih₂ hp.2, ih₁ hp.1]
  | iteT _ _ ih => simp only [progAll, Bool.and_eq_true] at hp; exact ih hp.1
  | iteF _ _ ih => simp only [progAll, Bool.and_eq_true] at hp; exact ih hp.2
  | whileF => rfl
  | whileT _ _ _ ihb ihw => rw [ihw hp, ihb (by simpa [progAll] using hp)]

/-! ## Facts that some instructions establish and others break -/

/-- Whether the fact is known after `p`, given whether it was known before. -/
def progFlow (f : M.Instr → Bool → Bool) : Prog M.Instr M.Cond → Bool → Bool
  | .block is, b => is.foldl (fun b i => f i b) b
  | .seq p q, b => progFlow f q (progFlow f p b)
  | .ite _ p q, b => progFlow f p b && progFlow f q b
  | .while _ p, b => b && progFlow f p b

theorem exec_flow (M : Isa) {H : M.State → Prop} {f : M.Instr → Bool → Bool}
    (hf : ∀ i b s, (b = true → H s) → f i b = true → H (M.step i s)) {p : Prog M.Instr M.Cond} {s s' t}
    (e : M.Exec p s s' t) : ∀ b, (b = true → H s) → progFlow f p b = true → H s' := by
  induction e with
  | @block is s =>
    induction is generalizing s with
    | nil => exact fun _ h hc => h hc
    | cons i is ih => exact fun b h hc => ih (f i b) (hf i b s h) hc
  | seq _ _ ihp ihq => exact fun b h hc => ihq _ (ihp b h) hc
  | iteT _ _ ih => intro b h hc; simp only [progFlow, Bool.and_eq_true] at hc; exact ih b h hc.1
  | iteF _ _ ih => intro b h hc; simp only [progFlow, Bool.and_eq_true] at hc; exact ih b h hc.2
  | whileF _ => intro b h hc; simp only [progFlow, Bool.and_eq_true] at hc; exact h hc.1
  | whileT _ _ _ ihb ihw =>
    intro b h hc
    have hc' := hc
    simp only [progFlow, Bool.and_eq_true] at hc'
    exact ihw b (fun _ => ihb b h hc'.2) hc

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

end Isa
end VB64
