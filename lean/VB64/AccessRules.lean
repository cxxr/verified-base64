import VB64.Access
import VB64.SpecBlocks

/-! The body invariant reserves the full remaining source and destination.
The read credit of a vector iteration can exceed its consumption. The
difference remains available to the next iteration. -/

namespace VB64.Access
open Isa

/-- Arithmetic about buffer capacities. -/
macro "caps" : tactic => `(tactic|
  (simp only [encCap, decCap, rawCap, ite_true, ite_false, Bool.false_eq_true]; omega))

namespace Model

variable {M : Isa} {R : Type} {w : Nat} [DecidableEq R] (m : Model M R w)
  {b : Bounds} {cap : Nat → Nat} {lo : Nat} {is : List M.Instr}

def left (s : M.State) := (m.reg s m.len).toNat

def Inv (b : Bounds) (cap : Nat → Nat) (lo : Nat) (s : M.State) : Prop :=
  m.Stack b b.frame s ∧ lo ≤ m.left s ∧ m.Room b s (m.left s) (cap (m.left s)) (m.left s)

abbrev Body (b : Bounds) (cap : Nat → Nat) (lo : Nat) (p : Prog M.Instr M.Cond) :=
  M.Triple (m.allowed b) (m.Inv b cap lo) p (m.Inv b cap lo)

abbrev Last (b : Bounds) (cap : Nat → Nat) (lo : Nat) (p : Prog M.Instr M.Cond) :=
  M.Triple (m.allowed b) (m.Inv b cap lo) p (m.Stack b b.frame)

theorem setup
    (ok : m.verify b.frame b.args true ⟨0,0,0,b.frame⟩ ⟨0,0,0,b.frame⟩ is = true) :
    m.Body b cap lo (.block is) := by
  apply Triple.block
  intro s h
  have start : m.Holds b true (m.left s) (cap (m.left s)) (m.left s) ⟨0,0,0,b.frame⟩ s :=
    ⟨h.1, fun _ => by simpa only [Nat.zero_add] using h.2.2⟩
  obtain ⟨a, hs, hr⟩ := m.verify_sound ok s start
  have u := hr rfl
  simp only [Nat.zero_add] at u
  have he : m.left (M.runBlock is s) = m.left s := u.2.2
  exact ⟨a, hs, he.symm ▸ h.2.1, by rw [he]; exact u⟩

/-- Only the stack pointer must be tracked in the prologue and epilogue. -/
theorem stackOnly {d d'}
    (ok : m.verify b.frame b.args false ⟨0,0,0,d'⟩ ⟨0,0,0,d⟩ is = true) :
    M.Triple (m.allowed b) (m.Stack b d) (.block is) (m.Stack b d') := by
  apply Triple.block
  intro s h
  have start : m.Holds b false 0 0 0 ⟨0,0,0,d⟩ s := ⟨h, by simp⟩
  obtain ⟨a, hs, _⟩ := m.verify_sound ok s start
  exact ⟨a, hs⟩

theorem bulk (read used wrote : Nat) {c : M.Cond}
    (guard : ∀ s, M.test c s = true → read ≤ m.left s)
    (sizes : ∀ n, read ≤ n → used + lo ≤ n ∧ used ≤ read ∧ cap n = wrote + cap (n-used))
    (ok : m.verify b.frame b.args true ⟨read-used,0,0,b.frame⟩ ⟨read,wrote,used,b.frame⟩ is = true) :
    m.Body b cap lo (.while c (.block is)) := by
  apply Triple.loop
  apply Triple.block
  rintro s ⟨⟨hs, _, hr⟩, ht⟩
  let n := m.left s
  have ge : read ≤ n := guard s ht
  obtain ⟨h1,h2,h3⟩ := sizes n ge
  have start : m.Holds b true (n-read) (cap (n-used)) (n-used) ⟨read,wrote,used,b.frame⟩ s := by
    refine ⟨hs, fun _ => ?_⟩
    change m.Room b s (read+(n-read)) (wrote+cap (n-used)) (used+(n-used))
    rw [Nat.add_sub_of_le ge, ← h3, Nat.add_sub_of_le (show used ≤ n by omega)]
    exact hr
  obtain ⟨a, hsp, room⟩ := m.verify_sound ok s start
  have u := room rfl
  simp only [Nat.zero_add] at u
  have he : m.left (M.runBlock is s) = n-used := u.2.2
  refine ⟨a, hsp, by omega, ?_⟩
  rw [he]
  rw [show read-used+(n-read) = n-used by omega] at u
  exact u

theorem tail (rd wr spare : Nat) {P : M.State → Prop}
    (h : ∀ s, P s → m.Inv b cap lo s ∧ rd ≤ m.left s ∧ wr ≤ cap (m.left s))
    (ok : m.verify b.frame b.args true ⟨spare,0,0,b.frame⟩ ⟨rd,wr,0,b.frame⟩ is = true) :
    M.Triple (m.allowed b) P (.block is) (m.Stack b b.frame) := by
  apply Triple.block
  intro s hp
  obtain ⟨⟨hs, _, hr⟩, hl, hw⟩ := h s hp
  have start : m.Holds b true (m.left s-rd) (cap (m.left s)-wr) (m.left s) ⟨rd,wr,0,b.frame⟩ s := by
    refine ⟨hs, fun _ => ?_⟩
    simp only [Nat.zero_add, Nat.add_sub_of_le hl, Nat.add_sub_of_le hw]
    exact hr
  obtain ⟨a, hsp, _⟩ := m.verify_sound ok s start
  exact ⟨a, hsp⟩

theorem encTails (pad : Bool) (r1 r2 : Nat) {c1 c2 : M.Cond} {a d : List M.Instr}
    (h1 : ∀ s, M.test c1 s = true → m.left s = 1)
    (h2 : ∀ s, M.test c2 s = true → m.left s = 2)
    (ok1 : m.verify b.frame b.args true ⟨r1,0,0,b.frame⟩ ⟨1,encCap pad 1,0,b.frame⟩ a = true)
    (ok2 : m.verify b.frame b.args true ⟨r2,0,0,b.frame⟩ ⟨2,encCap pad 2,0,b.frame⟩ d = true) :
    m.Last b (encCap pad) 0 (.ite c1 (.block a) (.ite c2 (.block d) (.block []))) := by
  apply Triple.branch
  · refine m.tail (cap := encCap pad) (lo := 0) 1 (encCap pad 1) r1 ?_ ok1
    rintro s ⟨inv, ht⟩
    exact ⟨inv, by rw [h1 s ht]; decide, by rw [h1 s ht]; exact Nat.le_refl _⟩
  · apply Triple.branch
    · refine m.tail (cap := encCap pad) (lo := 0) 2 (encCap pad 2) r2 ?_ ok2
      rintro s ⟨⟨inv,_⟩, ht⟩
      exact ⟨inv, by rw [h2 s ht]; decide, by rw [h2 s ht]; exact Nat.le_refl _⟩
    · apply Triple.block; exact fun _ h => ⟨trivial, h.1.1.1⟩

theorem decTail (spare : Nat)
    (ok : m.verify b.frame b.args true ⟨spare,0,0,b.frame⟩ ⟨4,3,0,b.frame⟩ is = true) :
    m.Last b (decCap true) 4 (.block is) := by
  refine m.tail (cap := decCap true) (lo := 4) 4 3 spare ?_ ok
  intro s h
  exact ⟨h, h.2.1, by have := h.2.1; caps⟩

/-- A nonempty, aligned input has a whole final quad. Subsequent decode
loops always reserve at least four bytes. -/
theorem decGuard {c z : M.Cond} {p : Prog M.Instr M.Cond} {bad : List M.Instr}
    (hn : ∀ s, M.test c s = true → M.test z s = false → 4 ≤ m.left s)
    (main : m.Last b (decCap true) 4 p)
    (ok : m.verify b.frame b.args false ⟨0,0,0,b.frame⟩ ⟨0,0,0,b.frame⟩ bad = true) :
    m.Last b (decCap true) 0 (.ite c (.ite z (.block []) p) (.block bad)) := by
  apply Triple.branch
  · apply Triple.branch
    · apply Triple.block; exact fun _ h => ⟨trivial, h.1.1.1⟩
    · apply Triple.pre main; exact fun s h => ⟨h.1.1.1, hn s h.1.2 h.2, h.1.1.2.2⟩
  · apply Triple.pre (m.stackOnly ok); exact fun _ h => h.1.1

/-- Without padding the loops leave 0 to 3 chars. Three carry two bytes, two
carry one, and a single char is an error that touches no memory. -/
theorem decRawTails (r3 r2 : Nat) {c3 c2 c1 : M.Cond} {a3 a2 a1 : List M.Instr}
    (h3 : ∀ s, M.test c3 s = true → m.left s = 3)
    (h2 : ∀ s, M.test c2 s = true → m.left s = 2)
    (ok3 : m.verify b.frame b.args true ⟨r3,0,0,b.frame⟩ ⟨3,2,0,b.frame⟩ a3 = true)
    (ok2 : m.verify b.frame b.args true ⟨r2,0,0,b.frame⟩ ⟨2,1,0,b.frame⟩ a2 = true)
    (ok1 : m.verify b.frame b.args false ⟨0,0,0,b.frame⟩ ⟨0,0,0,b.frame⟩ a1 = true) :
    m.Last b (decCap false) 0
      (.ite c3 (.block a3) (.ite c2 (.block a2) (.ite c1 (.block a1) (.block [])))) := by
  apply Triple.branch
  · refine m.tail (cap := decCap false) (lo := 0) 3 2 r3 ?_ ok3
    rintro s ⟨inv, ht⟩
    exact ⟨inv, by rw [h3 s ht]; decide, by rw [h3 s ht]; decide⟩
  apply Triple.branch
  · refine m.tail (cap := decCap false) (lo := 0) 2 1 r2 ?_ ok2
    rintro s ⟨⟨inv, _⟩, ht⟩
    exact ⟨inv, by rw [h2 s ht]; decide, by rw [h2 s ht]; decide⟩
  apply Triple.branch
  · apply Triple.pre (m.stackOnly ok1); exact fun _ h => h.1.1.1.1
  · apply Triple.block; exact fun _ h => ⟨trivial, h.1.1.1.1⟩

def buffers (s : M.State) (cap : Nat → Nat) : Bounds :=
  { input := ⟨(m.reg s m.src).toNat, m.left s⟩
    output := ⟨(m.reg s m.dst).toNat, cap (m.left s)⟩
    top := (m.reg s m.sp).toNat }

omit [DecidableEq R] in
theorem start (s : M.State) (cap : Nat → Nat)
    (hs : (m.reg s m.src).toNat + m.left s < 2^w)
    (hd : (m.reg s m.dst).toNat + cap (m.left s) < 2^w) :
    m.Inv (m.buffers s cap) cap 0 s :=
  ⟨⟨rfl, Nat.le_refl _, Nat.zero_le _, (m.reg s m.sp).isLt⟩, Nat.zero_le _,
   ⟨Nat.le_refl _,Nat.le_refl _,hs⟩, ⟨Nat.le_refl _,Nat.le_refl _,hd⟩, rfl⟩

end Model

/-- Run the block verifier for either alphabet. -/
macro "verify" : tactic => `(tactic|
  (dsimp only [Model.buffers]; cases ‹Alphabet› <;> decide +kernel))

end VB64.Access
