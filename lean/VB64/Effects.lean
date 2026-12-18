import VB64.AccessRules
import VB64.Spec

/-! Relate the bounds checks to the actual ISA step functions. Vary the
entire incoming memory, fixing only the declared read window. A load must
leave memory unchanged and produce identical registers. A store must perform
exactly one Mem.write of the declared length, independent of old memory. -/

namespace VB64.Access

variable {R S : Type} {w : Nat}
abbrev Bytes (w : Nat) := BitVec w → Byte

def Window (m m' : Bytes w) (a : BitVec w) (n : Nat) : Prop :=
  ∀ j : Fin n, m' (a + BitVec.ofNat w j.val) = m (a + BitVec.ofNat w j.val)

theorem Window.first {m m' : Bytes w} {a : BitVec w} {n} (h : Window m m' a (n+1)) :
    m' a = m a := by simpa using h 0

def Ref.Effect (get : R → BitVec w) (sp : R) (m : Bytes w)
    (run : Bytes w → S) (put : S → Bytes w → S)
    (write : Bytes w → BitVec w → List Byte → Bytes w) : Ref R → Prop
  | .read r k n =>
      ∀ m', Window m m' (get r + BitVec.ofNat w k) n → run m' = put (run m) m'
  | .write r k n =>
      ∃ bs, bs.length = n ∧ ∀ m', run m' = put (run m) (write m' (get r + BitVec.ofNat w k) bs)
  | .push n =>
      ∃ bs, bs.length = n ∧ ∀ m', run m' = put (run m) (write m' (get sp - BitVec.ofNat w n) bs)
  | _ => ∀ m', run m' = put (run m) m'

/-- Every actual byte address, including the last lane of a SIMD access,
agrees with its natural-number address and lies in the authorized interval. -/
theorem Span.byte {b : Span} {a : BitVec w} {k n : Nat}
    (h : b.fits w (a.toNat+k) n) (j : Fin n) :
    (a + BitVec.ofNat w k + BitVec.ofNat w j.val).toNat = a.toNat+k+j.val ∧
    b.base ≤ a.toNat+k+j.val ∧ a.toNat+k+j.val < b.base+b.size := by
  unfold fits at h
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show k < 2^w by omega),
      Nat.mod_eq_of_lt (show a.toNat+k < 2^w by omega),
      Nat.mod_eq_of_lt (show j.val < 2^w by omega),
      Nat.mod_eq_of_lt (show a.toNat+k+j.val < 2^w by omega)]
  omega

/-- A caller-supplied permission map, indexed by machine byte address. -/
structure Permissions (w : Nat) where
  read : BitVec w → Prop
  write : BitVec w → Prop

def Span.mapped (b : Span) (p : BitVec w → Prop) : Prop :=
  ∀ a, b.base ≤ a.toNat → a.toNat < b.base + b.size → p a

structure Mapped (b : Bounds) (p : Permissions w) : Prop where
  input : b.input.mapped p.read
  output : b.output.mapped p.write
  stackRead : (Span.mk (b.top-b.frame) (b.frame+b.args)).mapped p.read
  stackWrite : (Span.mk (b.top-b.frame) b.frame).mapped p.write

/-- Check permissions at the ISA's modular addresses, byte by byte. -/
def Ref.permitted (p : Permissions w) (get : R → BitVec w) (sp : R) : Ref R → Prop
  | .read r k n => ∀ j : Fin n, p.read (get r + BitVec.ofNat w k + BitVec.ofNat w j.val)
  | .write r k n => ∀ j : Fin n, p.write (get r + BitVec.ofNat w k + BitVec.ofNat w j.val)
  | .push n => ∀ j : Fin n, p.write (get sp - BitVec.ofNat w n + BitVec.ofNat w j.val)
  | .literal size n => ∀ j : Fin n, j.val < size
  | .none => True

private theorem window_mapped {b : Span} {p : BitVec w → Prop} {a : BitVec w} {k n}
    (hm : b.mapped p) (h : b.fits w (a.toNat+k) n) (j : Fin n) :
    p (a + BitVec.ofNat w k + BitVec.ofNat w j.val) := by
  obtain ⟨he, hl, hu⟩ := Span.byte h j
  exact hm _ (he.symm ▸ hl) (he.symm ▸ hu)

variable {M : Isa} {b : Bounds} {p : Permissions w}

theorem Model.permitted (m : Model M R w) (hm : Mapped b p) (i : M.Instr) (s : M.State)
    (ok : m.allowed b i s) : (m.ref i).permitted p (m.reg s) m.sp := by
  cases e : m.ref i <;> simp only [Model.allowed, e, Ref.permitted] at ok ⊢
  case literal => intro j; omega
  case read =>
    rcases ok with a | ⟨_, a⟩
    · exact window_mapped hm.input a
    · exact window_mapped hm.stackRead a
  case write => exact window_mapped hm.output ok
  case push n =>
    obtain ⟨hle, h⟩ := ok
    have ha : (m.reg s m.sp - BitVec.ofNat w n).toNat = (m.reg s m.sp).toNat - n := by
      have := (m.reg s m.sp).isLt
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2^w by omega),
        show 2^w - n + (m.reg s m.sp).toNat = (m.reg s m.sp).toNat - n + 2^w by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [← ha] at h
    simpa using window_mapped (k := 0) hm.stackWrite h

/-- Combine a routine's correctness and safety theorems. The very same
postcondition is achievable with all byte permissions enforced. -/
theorem Model.checked_terminates (m : Model M R w) {code : Prog M.Instr M.Cond} {s Q}
    (hm : Mapped b p) (ht : M.Terminates code s Q)
    (hs : ∀ {u t}, M.Exec code s u t → M.Checked (m.allowed b) code s u t) :
    ∃ u t, M.Checked (fun i a => (m.ref i).permitted p (m.reg a) m.sp) code s u t ∧ Q u := by
  obtain ⟨u, t, e, hq⟩ := ht
  exact ⟨u, t, (hs e).mono (m.permitted hm), hq⟩

end VB64.Access
