import VB64.Arm32.Mem

set_option linter.deprecated false

/-! Lemmas about `Mem32.read` / `Mem32.write` under no-wraparound hypotheses
    (the 32-bit copies of `VB64.MemLemmas`). -/

namespace VB64.Arm32

theorem toNat_add_of_lt32 {a : BitVec 32} {k : Nat} (h : a.toNat + k < 2 ^ 32) :
    (a + BitVec.ofNat 32 k).toNat = a.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

@[simp] theorem Mem32.read_length (m : Mem32) (a : BitVec 32) (n : Nat) : (m.read a n).length = n := by
  simp [Mem32.read]

@[simp] theorem Mem32.read_getElem (m : Mem32) (a : BitVec 32) (n i : Nat) (h : i < (m.read a n).length) :
    (m.read a n)[i] = m (a + BitVec.ofNat 32 i) := by
  simp [Mem32.read]

theorem Mem32.write_apply (m : Mem32) (a : BitVec 32) (l : List Byte) (x : BitVec 32) :
    m.write a l x = if h : (x - a).toNat < l.length then l[(x - a).toNat] else m x := rfl

/-- Writing outside a range leaves reads of it unchanged. -/
theorem Mem32.read_write_disjoint (m : Mem32) (a d : BitVec 32) (n : Nat) (l : List Byte)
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

theorem Mem32.write_append (m : Mem32) (a : BitVec 32) (l₁ l₂ : List Byte)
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
  · have e : (x - (a + BitVec.ofNat 32 l₁.length)).toNat = (x - a).toNat - l₁.length ∨
        (x - (a + BitVec.ofNat 32 l₁.length)).toNat ≥ l₂.length := by rw [ha]; omega
    by_cases h2 : (x - a).toNat < l₁.length + l₂.length
    · have e' : (x - (a + BitVec.ofNat 32 l₁.length)).toNat = (x - a).toNat - l₁.length := by
        rw [ha]; omega
      rw [dif_pos (by omega), dif_pos h2, List.getElem_append_right (by omega)]
      simp only [e']
    · rw [dif_neg (by omega), dif_neg h1, dif_neg h2]

/-- A sub-range of a read. -/
theorem Mem32.read_sub (m : Mem32) (a : BitVec 32) (n j k : Nat) (h : j + k ≤ n) :
    m.read (a + BitVec.ofNat 32 j) k = ((m.read a n).drop j).take k := by
  apply List.ext_getElem (by simp; omega)
  intro i h1 h2
  simp only [read_getElem, List.getElem_take, List.getElem_drop]
  congr 1
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp

theorem Mem32.read_take (m : Mem32) (a : BitVec 32) (n j : Nat) (h : j ≤ n) :
    m.read a j = (m.read a n).take j := by
  have := Mem32.read_sub m a n 0 j (by omega)
  simpa using this

theorem take_add_chunk32 {α} (l : List α) (j k : Nat) :
    l.take (j + k) = l.take j ++ (l.drop j).take k := by
  rw [List.take_add]

theorem Mem32.read_getD (m : Mem32) (a : BitVec 32) (n i : Nat) (h : i < n) :
    (m.read a n).getD i 0 = m (a + BitVec.ofNat 32 i) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega)]; simp

theorem Mem32.write_nil (m : Mem32) (a : BitVec 32) : m.write a [] = m := by
  funext x; simp [Mem32.write]

end VB64.Arm32
