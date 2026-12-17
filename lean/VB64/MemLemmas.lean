import VB64.Mem

/-! Lemmas about `Mem.read` / `Mem.write` under no-wraparound hypotheses. -/

namespace VB64

theorem toNat_add_of_lt {a : BitVec 64} {k : Nat} (h : a.toNat + k < 2 ^ 64) :
    (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

@[simp] theorem Mem.read_length (m : Mem) (a : BitVec 64) (n : Nat) : (m.read a n).length = n := by
  simp [Mem.read]

@[simp] theorem Mem.read_getElem (m : Mem) (a : BitVec 64) (n i : Nat) (h : i < (m.read a n).length) :
    (m.read a n)[i] = m (a + BitVec.ofNat 64 i) := by
  simp [Mem.read]

theorem Mem.write_apply (m : Mem) (a : BitVec 64) (l : List Byte) (x : BitVec 64) :
    m.write a l x = if h : (x - a).toNat < l.length then l[(x - a).toNat] else m x := rfl

/-- Writing outside a range leaves reads of it unchanged. -/
theorem Mem.read_write_disjoint (m : Mem) (a d : BitVec 64) (n : Nat) (l : List Byte)
    (ha : a.toNat + n ≤ 2 ^ 64) (hd : d.toNat + l.length ≤ 2 ^ 64)
    (hdisj : d.toNat + l.length ≤ a.toNat ∨ a.toNat + n ≤ d.toNat) :
    (m.write d l).read a n = m.read a n := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [read_getElem, write_apply]
  rw [dif_neg]
  simp at h1
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  have : (a.toNat + i % 2 ^ 64) % 2 ^ 64 = a.toNat + i := by omega
  rw [this]; omega

theorem Mem.write_append (m : Mem) (a : BitVec 64) (l₁ l₂ : List Byte)
    (h : l₁.length + l₂.length < 2 ^ 64) :
    (m.write a l₁).write (a + BitVec.ofNat 64 l₁.length) l₂ = m.write a (l₁ ++ l₂) := by
  funext x
  simp only [write_apply, List.length_append]
  have ha : (x - (a + BitVec.ofNat 64 l₁.length)).toNat =
      ((x - a).toNat + (2 ^ 64 - l₁.length)) % 2 ^ 64 := by
    rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := x.isLt; have := a.isLt; omega
  have hxa := (x - a).isLt
  by_cases h1 : (x - a).toNat < l₁.length
  · have : ¬ (x - (a + BitVec.ofNat 64 l₁.length)).toNat < l₂.length := by rw [ha]; omega
    rw [dif_neg this, dif_pos h1, dif_pos (by omega)]; rw [List.getElem_append_left]
  · have e : (x - (a + BitVec.ofNat 64 l₁.length)).toNat = (x - a).toNat - l₁.length ∨
        (x - (a + BitVec.ofNat 64 l₁.length)).toNat ≥ l₂.length := by rw [ha]; omega
    by_cases h2 : (x - a).toNat < l₁.length + l₂.length
    · have e' : (x - (a + BitVec.ofNat 64 l₁.length)).toNat = (x - a).toNat - l₁.length := by
        rw [ha]; omega
      rw [dif_pos (by omega), dif_pos h2, List.getElem_append_right (by omega)]
      simp only [e']
    · rw [dif_neg (by omega), dif_neg h1, dif_neg h2]

/-- A sub-range of a read. -/
theorem Mem.read_sub (m : Mem) (a : BitVec 64) (n j k : Nat) (h : j + k ≤ n) :
    m.read (a + BitVec.ofNat 64 j) k = ((m.read a n).drop j).take k := by
  apply List.ext_getElem (by simp; omega)
  intro i h1 h2
  simp only [read_getElem, List.getElem_take, List.getElem_drop]
  congr 1
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp

theorem Mem.read_take (m : Mem) (a : BitVec 64) (n j : Nat) (h : j ≤ n) :
    m.read a j = (m.read a n).take j := by
  have := Mem.read_sub m a n 0 j (by omega)
  simpa using this

theorem take_add_chunk {α} (l : List α) (j k : Nat) :
    l.take (j + k) = l.take j ++ (l.drop j).take k := by
  rw [List.take_add]

end VB64
