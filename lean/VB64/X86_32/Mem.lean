import VB64.Mem
import Std.Tactic.BVDecide

/-! # 32-bit byte-addressed memory for the i686 model

The definitions (`Mem`, `Mem.read`, `Mem.write`, `rd32`) are TRUSTED, like
`VB64/Mem.lean`; the lemmas below are proven. Addresses are `BitVec 32`, so
address arithmetic wraps modulo 2^32 as on the hardware. -/

set_option linter.deprecated false
set_option linter.unusedSimpArgs false

namespace VB64.X86_32

abbrev Mem := BitVec 32 → Byte

def Mem.read (m : Mem) (a : BitVec 32) (n : Nat) : List Byte :=
  List.ofFn (n := n) fun i => m (a + BitVec.ofNat 32 i.val)

def Mem.write (m : Mem) (a : BitVec 32) (l : List Byte) : Mem :=
  fun x => if h : (x - a).toNat < l.length then l[(x - a).toNat] else m x

/-- Little-endian 32-bit load. -/
def rd32 (m : Mem) (a : BitVec 32) : BitVec 32 :=
  m (a + 3) ++ m (a + 2) ++ m (a + 1) ++ m a

/-! ## Lemmas (untrusted, proven) -/

theorem add_sub_cancel_left' (a b : BitVec 32) : a + b - a = b := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_add]; omega

@[simp] theorem leBytes_length {w : Nat} (v : BitVec w) (n : Nat) : (leBytes v n).length = n := by
  simp [leBytes]

theorem toNat_add_of_lt {a : BitVec 32} {k : Nat} (h : a.toNat + k < 2 ^ 32) :
    (a + BitVec.ofNat 32 k).toNat = a.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

@[simp] theorem Mem.read_length (m : Mem) (a : BitVec 32) (n : Nat) : (m.read a n).length = n := by
  simp [Mem.read]

@[simp] theorem Mem.read_getElem (m : Mem) (a : BitVec 32) (n i : Nat) (h : i < (m.read a n).length) :
    (m.read a n)[i] = m (a + BitVec.ofNat 32 i) := by
  simp [Mem.read]

theorem Mem.write_apply (m : Mem) (a : BitVec 32) (l : List Byte) (x : BitVec 32) :
    m.write a l x = if h : (x - a).toNat < l.length then l[(x - a).toNat] else m x := rfl

theorem Mem.read_write_disjoint (m : Mem) (a d : BitVec 32) (n : Nat) (l : List Byte)
    (ha : a.toNat + n ≤ 2 ^ 32) (hd : d.toNat + l.length ≤ 2 ^ 32)
    (hdisj : d.toNat + l.length ≤ a.toNat ∨ a.toNat + n ≤ d.toNat) :
    (m.write d l).read a n = m.read a n := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [read_getElem, write_apply]
  rw [dif_neg]
  simp at h1
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  have : (a.toNat + i % 2 ^ 32) % 2 ^ 32 = a.toNat + i := by omega
  rw [this]; omega

theorem Mem.write_append (m : Mem) (a : BitVec 32) (l₁ l₂ : List Byte)
    (h : l₁.length + l₂.length < 2 ^ 32) :
    (m.write a l₁).write (a + BitVec.ofNat 32 l₁.length) l₂ = m.write a (l₁ ++ l₂) := by
  funext x
  simp only [write_apply, List.length_append]
  have ha : (x - (a + BitVec.ofNat 32 l₁.length)).toNat =
      ((x - a).toNat + (2 ^ 32 - l₁.length)) % 2 ^ 32 := by
    rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := x.isLt; have := a.isLt; omega
  have hxa := (x - a).isLt
  by_cases h1 : (x - a).toNat < l₁.length
  · have : ¬ (x - (a + BitVec.ofNat 32 l₁.length)).toNat < l₂.length := by rw [ha]; omega
    rw [dif_neg this, dif_pos h1, dif_pos (by omega)]; rw [List.getElem_append_left]
  · by_cases h2 : (x - a).toNat < l₁.length + l₂.length
    · have e' : (x - (a + BitVec.ofNat 32 l₁.length)).toNat = (x - a).toNat - l₁.length := by
        rw [ha]; omega
      rw [dif_pos (by omega), dif_pos h2, List.getElem_append_right (by omega)]
      simp only [e']
    · rw [dif_neg (by omega), dif_neg h1, dif_neg h2]

/-- A write below an earlier, adjacent write (as consecutive pushes do). -/
theorem Mem.write_prepend (m : Mem) (a : BitVec 32) (l₁ l₂ : List Byte)
    (h : l₁.length + l₂.length < 2 ^ 32) :
    (m.write (a + BitVec.ofNat 32 l₁.length) l₂).write a l₁ = m.write a (l₁ ++ l₂) := by
  funext x
  simp only [write_apply, List.length_append]
  have ha : (x - (a + BitVec.ofNat 32 l₁.length)).toNat =
      ((x - a).toNat + (2 ^ 32 - l₁.length)) % 2 ^ 32 := by
    rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := x.isLt; have := a.isLt; omega
  have hxa := (x - a).isLt
  by_cases h1 : (x - a).toNat < l₁.length
  · rw [dif_pos h1, dif_pos (by omega), List.getElem_append_left]
  · by_cases h2 : (x - a).toNat < l₁.length + l₂.length
    · have e' : (x - (a + BitVec.ofNat 32 l₁.length)).toNat = (x - a).toNat - l₁.length := by
        rw [ha]; omega
      rw [dif_neg h1, dif_pos h2, List.getElem_append_right (by omega), dif_pos (by omega)]
      simp only [e']
    · have : ¬ (x - (a + BitVec.ofNat 32 l₁.length)).toNat < l₂.length := by rw [ha]; omega
      rw [dif_neg h1, dif_neg h2, dif_neg this]

theorem Mem.read_sub (m : Mem) (a : BitVec 32) (n j k : Nat) (h : j + k ≤ n) :
    m.read (a + BitVec.ofNat 32 j) k = ((m.read a n).drop j).take k := by
  apply List.ext_getElem (by simp; omega)
  intro i h1 h2
  simp only [read_getElem, List.getElem_take, List.getElem_drop]
  congr 1
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp

theorem Mem.read_take (m : Mem) (a : BitVec 32) (n j : Nat) (h : j ≤ n) :
    m.read a j = (m.read a n).take j := by
  have := Mem.read_sub m a n 0 j (by omega)
  simpa using this

theorem Mem.write_nil (m : Mem) (a : BitVec 32) : m.write a [] = m := by
  funext x; simp [Mem.write]

theorem Mem.read_getD (m : Mem) (a : BitVec 32) (n i : Nat) (h : i < n) :
    (m.read a n).getD i 0 = m (a + BitVec.ofNat 32 i) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega)]; simp

/-- Reading back what was written. -/
theorem Mem.read_write_same (m : Mem) (a : BitVec 32) (l : List Byte) (h : l.length < 2 ^ 32) :
    (m.write a l).read a l.length = l := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [read_getElem, write_apply]
  have e : (a + BitVec.ofNat 32 i - a).toNat = i := by
    rw [add_sub_cancel_left']; simp at h1; simp; omega
  rw [dif_pos (by rw [e]; simpa using h1)]; simp only [e]

theorem Mem.read_write_inside (m : Mem) (d a : BitVec 32) (n : Nat) (l : List Byte) (j : Nat)
    (hj : j + n ≤ l.length) (ha : a = d + BitVec.ofNat 32 j) (h : l.length < 2 ^ 32) :
    (m.write d l).read a n = (l.drop j).take n := by
  subst ha
  apply List.ext_getElem (by simp; omega)
  intro i h1 h2
  simp only [read_getElem, write_apply, List.getElem_take, List.getElem_drop]
  simp at h1
  have e : (d + BitVec.ofNat 32 j + BitVec.ofNat 32 i - d).toNat = j + i := by
    rw [BitVec.add_assoc, add_sub_cancel_left']; simp; omega
  rw [dif_pos (by rw [e]; omega)]; simp only [e]

theorem Mem.read4 (m : Mem) (a : BitVec 32) :
    m.read a 4 = [m a, m (a + 1), m (a + 2), m (a + 3)] := by
  simp [Mem.read, List.ofFn_succ]

theorem rd32_congr {m m' : Mem} {a : BitVec 32} (h : m.read a 4 = m'.read a 4) : rd32 m a = rd32 m' a := by
  rw [Mem.read4, Mem.read4] at h
  simp only [List.cons.injEq, and_true] at h
  obtain ⟨h0, h1, h2, h3⟩ := h
  simp only [rd32, h0, h1, h2, h3]

theorem Mem.write_at (m : Mem) (a : BitVec 32) (l : List Byte) (k : Nat) (hk : k < l.length)
    (hl : l.length < 2 ^ 32) : m.write a l (a + BitVec.ofNat 32 k) = l[k] := by
  have e : (a + BitVec.ofNat 32 k - a).toNat = k := by
    rw [add_sub_cancel_left']; simp; omega
  rw [Mem.write_apply, dif_pos (by rw [e]; exact hk)]; simp only [e]

theorem rd32_leBytes (m : Mem) (a : BitVec 32) (v : BitVec 32) : rd32 (m.write a (leBytes v 4)) a = v := by
  unfold rd32
  have h0 := Mem.write_at m a (leBytes v 4) 0 (by simp) (by simp)
  have h1 := Mem.write_at m a (leBytes v 4) 1 (by simp) (by simp)
  have h2 := Mem.write_at m a (leBytes v 4) 2 (by simp) (by simp)
  have h3 := Mem.write_at m a (leBytes v 4) 3 (by simp) (by simp)
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at h0
  rw [show (3 : BitVec 32) = BitVec.ofNat 32 3 from rfl, show (2 : BitVec 32) = BitVec.ofNat 32 2 from rfl,
    show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl, h3, h2, h1]
  rw [h0]
  simp [leBytes]
  bv_decide

theorem rd32_of_read {m : Mem} {a v : BitVec 32} (h : m.read a 4 = leBytes v 4) : rd32 m a = v := by
  rw [rd32_congr (m' := m.write a (leBytes v 4)), rd32_leBytes]
  rw [h]; have := Mem.read_write_same m a (leBytes v 4) (by simp); simpa using this.symm

end VB64.X86_32
