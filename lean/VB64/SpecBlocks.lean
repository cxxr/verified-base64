import VB64.SpecProofs

/-! Block-structured facts about `encode`, used to connect kernels to the spec. -/

namespace VB64

@[simp] theorem encodeGroup_length (a b c : Byte) : (encodeGroup a b c).length = 4 := rfl

theorem encode_length : ∀ xs : List Byte, (encode xs).length = (xs.length + 2) / 3 * 4
  | a :: b :: c :: r => by
      simp only [encode, List.length_append, encodeGroup_length, encode_length r, List.length_cons]
      omega
  | [_, _] => by simp [encode, encodeGroup]
  | [_] => by simp [encode, encodeGroup]
  | [] => rfl

theorem encode_append : ∀ xs ys : List Byte, xs.length % 3 = 0 →
    encode (xs ++ ys) = encode xs ++ encode ys
  | [], ys, _ => by simp [encode]
  | a :: b :: c :: r, ys, h => by
      simp only [List.cons_append, encode, List.append_assoc]
      rw [encode_append r ys (by simp at h; omega)]
  | [_], _, h | [_, _], _, h => by simp at h

def grp (xs : List Byte) (i : Nat) : List Byte :=
  encodeGroup (xs.getD (3 * i) 0) (xs.getD (3 * i + 1) 0) (xs.getD (3 * i + 2) 0)

theorem encode_getElem : ∀ (xs : List Byte), xs.length % 3 = 0 →
    ∀ i j (h : 4 * i + j < (encode xs).length), j < 4 →
      (encode xs)[4 * i + j] = (grp xs i).getD j 0
  | [], _, i, j, h, _ => by simp [encode] at h
  | a :: b :: c :: r, hl, i, j, h, hj => by
      simp only [encode]
      cases i with
      | zero =>
        simp only [Nat.mul_zero, Nat.zero_add] at h ⊢
        rw [List.getElem_append_left (by simp; omega)]
        simp only [grp, List.getD_eq_getElem?_getD, List.getD_cons_zero]
        rw [List.getElem?_eq_getElem (by simp; omega)]; simp
      | succ i =>
        have hr : r.length % 3 = 0 := by simp at hl; omega
        rw [List.getElem_append_right (by simp; omega)]
        have e : 4 * (i + 1) + j - (encodeGroup a b c).length = 4 * i + j := by simp; omega
        simp only [e]
        rw [encode_getElem r hr i j _ hj]
        · simp only [grp]; congr 1 <;> simp [Nat.mul_succ, List.getD_cons_succ] <;> rfl
  | [_], hl, _, _, _, _ | [_, _], hl, _, _, _, _ => by simp at hl

/-- Two-level extensionality for encode: a list of the right length whose
    entries match the spec group by group is the encoding. -/
theorem eq_encode_of (xs out : List Byte) (m : Nat) (hx : xs.length = 3 * m)
    (ho : out.length = 4 * m)
    (h : ∀ i < m, ∀ j < 4, ∀ (hp : 4 * i + j < out.length), out[4 * i + j] = (grp xs i).getD j 0) :
    out = encode xs := by
  have hl : (encode xs).length = 4 * m := by rw [encode_length, hx]; omega
  apply List.ext_getElem (by omega)
  intro p h1 h2
  have hp : 4 * (p / 4) + p % 4 = p := by omega
  have e1 := h (p / 4) (by omega) (p % 4) (by omega) (by omega)
  have e2 := encode_getElem xs (by omega) (p / 4) (p % 4) (by omega) (by omega)
  simp only [hp] at e1 e2
  rw [e1, e2]

end VB64
