import VB64.Machine

/-! Per-instruction safety for structured programs. A checked execution uses
the same steps and observations as Exec, with an additional guard *before*
every instruction, even if the instruction has no net effect on memory. -/

namespace VB64.Isa

variable (M : Isa) (g : M.Instr → M.State → Prop)

def BlockOK : List M.Instr → M.State → Prop
  | [], _ => True
  | i :: is, s => g i s ∧ BlockOK is (M.step i s)

inductive Checked : Prog M.Instr M.Cond → M.State → M.State → List Obs → Prop
  | block {is s} : M.BlockOK g is s →
      Checked (.block is) s (M.runBlock is s) (M.blockLeak is s)
  | seq {p q s u v a b} : Checked p s u a → Checked q u v b → Checked (.seq p q) s v (a ++ b)
  | iteT {c p q s u t} : M.test c s = true → Checked p s u t →
      Checked (.ite c p q) s u (.branch true :: t)
  | iteF {c p q s u t} : M.test c s = false → Checked q s u t →
      Checked (.ite c p q) s u (.branch false :: t)
  | whileF {c p s} : M.test c s = false → Checked (.while c p) s s [.branch false]
  | whileT {c p s u v a b} : M.test c s = true → Checked p s u a →
      Checked (.while c p) u v b → Checked (.while c p) s v (.branch true :: (a ++ b))

section
variable {M g} {f : M.Instr → M.State → Prop} {p : Prog M.Instr M.Cond} {s u t}

theorem BlockOK.mono (h : ∀ i s, g i s → f i s) {is} (ok : M.BlockOK g is s) :
    M.BlockOK f is s := by
  induction is generalizing s with
  | nil => trivial
  | cons i is ih => exact ⟨h i s ok.1, ih ok.2⟩

theorem Checked.mono (ok : M.Checked g p s u t) (h : ∀ i s, g i s → f i s) :
    M.Checked f p s u t := by
  induction ok with
  | block a => exact .block (BlockOK.mono h a)
  | seq _ _ a b => exact .seq a b
  | iteT hc _ a => exact .iteT hc a
  | iteF hc _ a => exact .iteF hc a
  | whileF hc => exact .whileF hc
  | whileT hc _ _ a b => exact .whileT hc a b

theorem Checked.exec (ok : M.Checked g p s u t) : M.Exec p s u t := by
  induction ok with
  | block => exact .block
  | seq _ _ a b => exact .seq a b
  | iteT hc _ a => exact .iteT hc a
  | iteF hc _ a => exact .iteF hc a
  | whileF hc => exact .whileF hc
  | whileT hc _ _ a b => exact .whileT hc a b

end

def Triple (P : M.State → Prop) (p : Prog M.Instr M.Cond) (Q : M.State → Prop) : Prop :=
  ∀ ⦃s u t⦄, M.Exec p s u t → P s → M.Checked g p s u t ∧ Q u

namespace Triple
variable {M g} {P Q R : M.State → Prop} {p q : Prog M.Instr M.Cond} {c : M.Cond}

theorem block {xs} (h : ∀ s, P s → M.BlockOK g xs s ∧ Q (M.runBlock xs s)) :
    M.Triple g P (.block xs) Q := by
  intro s u t e hp
  cases e
  exact ⟨.block (h s hp).1, (h s hp).2⟩

theorem seq (hp : M.Triple g P p Q) (hq : M.Triple g Q q R) :
    M.Triple g P (.seq p q) R := by
  intro s u t e h
  cases e with
  | seq a b =>
    obtain ⟨x, y⟩ := hp a h
    obtain ⟨z, w⟩ := hq b y
    exact ⟨.seq x z, w⟩

theorem branch (hp : M.Triple g (fun s => P s ∧ M.test c s = true) p Q)
    (hq : M.Triple g (fun s => P s ∧ M.test c s = false) q Q) :
    M.Triple g P (.ite c p q) Q := by
  intro s u t e h
  cases e with
  | iteT hc a => obtain ⟨x, y⟩ := hp a ⟨h, hc⟩; exact ⟨.iteT hc x, y⟩
  | iteF hc b => obtain ⟨x, y⟩ := hq b ⟨h, hc⟩; exact ⟨.iteF hc x, y⟩

theorem loop (hb : M.Triple g (fun s => P s ∧ M.test c s = true) p P) :
    M.Triple g P (.while c p) P := by
  intro s u t e h
  generalize he : Prog.while c p = code at e
  induction e with
  | whileF hc => cases he; exact ⟨.whileF hc, h⟩
  | whileT hc a _ _ ih =>
    cases he
    obtain ⟨x, y⟩ := hb a ⟨h, hc⟩
    obtain ⟨z, w⟩ := ih y rfl
    exact ⟨.whileT hc x z, w⟩
  | _ => cases he

theorem pre (hp : M.Triple g P p Q) (h : ∀ s, R s → P s) : M.Triple g R p Q :=
  fun _ _ _ e a => hp e (h _ a)

theorem post (hp : M.Triple g P p Q) (h : ∀ s, Q s → R s) : M.Triple g P p R :=
  fun _ _ _ e a => ⟨(hp e a).1, h _ (hp e a).2⟩

end Triple
end VB64.Isa

namespace VB64.Access

/-- Half-open interval. Compute the entire effective address and end over
naturals, so neither offset addition nor the last byte can wrap. -/
structure Span where
  base : Nat
  size : Nat

def Span.fits (b : Span) (w a n : Nat) : Prop :=
  b.base ≤ a ∧ a + n ≤ b.base + b.size ∧ a + n < 2^w

structure Bounds where
  input : Span
  output : Span
  top : Nat
  frame : Nat := 0
  args : Nat := 0

/-- Each modeled memory instruction has one contiguous footprint. Literal
pools live in the ISA's separate immutable table space, offset zero. -/
inductive Ref (R : Type) where
  | none
  | read (base : R) (offset width : Nat)
  | write (base : R) (offset width : Nat)
  | push (width : Nat)
  | literal (size width : Nat)

/-- Conservative change of one register. Unknown changes are allowed only
for registers whose values the checker need not track. -/
inductive Move where
  | up (n : Nat)
  | down (n : Nat)
  | unknown
  deriving DecidableEq

variable {w : Nat} {R : Type} {M : Isa}

/-- Match the existing observable address semantics. Constant tables are
separate from the data address space in these ISAs. -/
def Ref.observations (get : R → BitVec w) (sp : R) : Ref R → List Obs
  | .read r k _ | .write r k _ => [.addr ((get r + BitVec.ofNat w k).setWidth 64)]
  | .push n => [.addr ((get sp - BitVec.ofNat w n).setWidth 64)]
  | _ => []

def Move.matches (x y : BitVec w) : Move → Prop
  | .up n => y = x + BitVec.ofNat w n
  | .down n => y = x - BitVec.ofNat w n
  | .unknown => True

structure Model (M : Isa) (R : Type) (w : Nat) where
  reg : M.State → R → BitVec w
  src : R
  dst : R
  len : R
  sp : R
  ref : M.Instr → Ref R
  move : M.Instr → R → Move
  sound : ∀ i s r, Move.matches (reg s r) (reg (M.step i s) r) (move i r)

namespace Model
variable (m : Model M R w)

/-- Concrete permission check independent of the block verifier. A push may
write only below entry SP. Stack reads may also reach the argument slots. -/
def allowed (b : Bounds) (i : M.Instr) (s : M.State) : Prop :=
  let val := fun r => (m.reg s r).toNat
  match m.ref i with
  | .none => True
  | .literal size width => width ≤ size
  | .read r k n =>
      b.input.fits w (val r + k) n ∨
      (r = m.sp ∧ (Span.mk (b.top - b.frame) (b.frame + b.args)).fits w (val r + k) n)
  | .write r k n => b.output.fits w (val r + k) n
  | .push n => n ≤ val m.sp ∧ (Span.mk (b.top - b.frame) b.frame).fits w (val m.sp - n) n

/-- A block certificate tracks unconsumed bytes, counter credit and stack
depth. Extra bytes beyond these minima are carried unchanged. -/
structure Credit where
  rd : Nat
  wr : Nat
  count : Nat
  depth : Nat
  deriving DecidableEq

def Stack (b : Bounds) (d : Nat) (s : M.State) : Prop :=
  (m.reg s m.sp).toNat + d = b.top ∧ d ≤ b.frame ∧ b.frame ≤ b.top ∧ b.top + b.args < 2^w

def Room (b : Bounds) (s : M.State) (r d n : Nat) : Prop :=
  b.input.fits w (m.reg s m.src).toNat r ∧ b.output.fits w (m.reg s m.dst).toNat d ∧
    (m.reg s m.len).toNat = n

def Holds (b : Bounds) (body : Bool) (x y z : Nat) (c : Credit) (s : M.State) : Prop :=
  m.Stack b c.depth s ∧ (body = true → m.Room b s (c.rd+x) (c.wr+y) (c.count+z))

variable [DecidableEq R]

def canAccess (args frame : Nat) (body : Bool) (c : Credit) (i : M.Instr) : Bool :=
  match m.ref i with
  | .none => true
  | .literal size width => decide (width ≤ size)
  | .read r k n =>
      (body && decide (r = m.src ∧ k+n ≤ c.rd)) ||
      decide (r = m.sp ∧ k+n ≤ c.depth+args)
  | .write r k n => body && decide (r = m.dst ∧ k+n ≤ c.wr)
  | .push n => decide (c.depth+n ≤ frame)

theorem permit {b : Bounds} {body x y z c s i}
    (h : m.Holds b body x y z c s) (ok : m.canAccess b.args b.frame body c i = true) :
    m.allowed b i s := by
  obtain ⟨⟨ht, hd, hf, ha⟩, room⟩ := h
  cases e : m.ref i <;> simp only [allowed, canAccess, e, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at ok ⊢
  case literal => exact ok
  case read =>
    rcases ok with ⟨hb, rfl, hk⟩ | ⟨rfl, hk⟩
    · left; obtain ⟨h1, h2, h3⟩ := (room hb).1
      unfold Span.fits; omega
    · right; refine ⟨rfl, ?_⟩; simp only [Span.fits]; omega
  case write =>
    obtain ⟨hb, rfl, hk⟩ := ok
    obtain ⟨h1, h2, h3⟩ := (room hb).2.1
    unfold Span.fits; omega
  case push => simp only [Span.fits]; omega

end Model

def Move.inc : Move → Nat
  | .up n => n
  | _ => 0

def Move.dec : Move → Nat
  | .down n => n
  | _ => 0

private theorem inc_nat {a a' : BitVec w} {k : Nat}
    (h : Move.matches a a' (.up k)) (bound : a.toNat + k < 2^w) :
    a'.toNat = a.toNat + k := by
  change a' = _ at h
  rw [h, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2^w by omega),
    Nat.mod_eq_of_lt bound]

private theorem dec_nat {a a' : BitVec w} {k : Nat}
    (h : Move.matches a a' (.down k)) (bound : k ≤ a.toNat) :
    a'.toNat = a.toNat - k := by
  have lt := a.isLt
  change a' = _ at h
  rw [h, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2^w by omega)]
  rw [show 2^w - k + a.toNat = (a.toNat-k) + 2^w by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]

namespace Model
variable (m : Model M R w)

def canMove (frame : Nat) (body : Bool) (c : Credit) (i : M.Instr) : Bool :=
  let a := m.move i m.src
  let b := m.move i m.dst
  let n := m.move i m.len
  let p := m.move i m.sp
  decide (p ≠ .unknown ∧ p.inc ≤ c.depth ∧ c.depth + p.dec ≤ frame) &&
  (!body || decide (a = .up a.inc ∧ a.inc ≤ c.rd ∧ b = .up b.inc ∧ b.inc ≤ c.wr ∧
    (n = .down n.dec ∨ n = .up 0) ∧ n.dec ≤ c.count))

def advance (c : Credit) (i : M.Instr) : Credit :=
  ⟨c.rd - (m.move i m.src).inc, c.wr - (m.move i m.dst).inc,
   c.count - (m.move i m.len).dec, c.depth + (m.move i m.sp).dec - (m.move i m.sp).inc⟩

private theorem advance_span {a a' : BitVec w} {d : Move} {b : Span} {n x}
    (h : b.fits w a.toNat (n+x)) (e : Move.matches a a' d)
    (he : d = .up d.inc) (hl : d.inc ≤ n) :
    b.fits w a'.toNat (n-d.inc+x) := by
  unfold Span.fits at *
  rw [he] at e
  rw [inc_nat e (by omega)]
  omega

theorem advance_sound {b : Bounds} {body x y z c s i}
    (h : m.Holds b body x y z c s) (ok : m.canMove b.frame body c i = true) :
    m.Holds b body x y z (m.advance c i) (M.step i s) := by
  simp only [canMove, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq] at ok
  obtain ⟨⟨hsp, hd, hf, ha⟩, room⟩ := h
  obtain ⟨⟨hk, hu, hv⟩, track⟩ := ok
  constructor
  · have he := m.sound i s m.sp
    simp only [Stack, advance]
    cases hm : m.move i m.sp <;> rw [hm] at he hk hu hv <;>
      simp only [Move.inc, Move.dec] at hu hv ⊢
    · rw [inc_nat he (by omega)]; omega
    · rw [dec_nat he (by omega)]; omega
    · contradiction
  · intro hb
    obtain ⟨hs, hd', hn⟩ := room hb
    obtain ⟨a, al, d, dl, n, nl⟩ := track.resolve_left (by simp [hb])
    refine ⟨advance_span hs (m.sound i s m.src) a al,
      advance_span hd' (m.sound i s m.dst) d dl, ?_⟩
    have he := m.sound i s m.len
    simp only [advance]
    rcases n with h | h
    · rw [h] at he
      rw [dec_nat he (by omega)]
      omega
    · rw [h] at he ⊢
      rw [inc_nat he (by exact (m.reg s m.len).isLt)]
      simp [Move.dec, hn]

variable [DecidableEq R]

/-- Check each instruction at its own incoming credit. Only the closed
instruction lists and small credit values are reduced by decide. -/
def verify (frame args : Nat) (body : Bool) (finish : Credit) : Credit → List M.Instr → Bool
  | c, [] => decide (c = finish)
  | c, i :: is => m.canAccess args frame body c i && m.canMove frame body c i &&
      verify frame args body finish (m.advance c i) is

theorem verify_sound {b : Bounds} {body x y z finish} {c : Credit} {is : List M.Instr}
    (ok : m.verify b.frame b.args body finish c is = true) (s : M.State)
    (h : m.Holds b body x y z c s) :
    M.BlockOK (m.allowed b) is s ∧ m.Holds b body x y z finish (M.runBlock is s) := by
  induction is generalizing c s with
  | nil =>
    simp only [verify, decide_eq_true_eq] at ok
    exact ⟨trivial, ok ▸ h⟩
  | cons i is ih =>
    simp only [verify, Bool.and_eq_true] at ok
    obtain ⟨a, v⟩ := ih ok.2 _ (m.advance_sound h ok.1.2)
    exact ⟨⟨m.permit h ok.1.1, a⟩, v⟩

end Model
end VB64.Access
