import VB64.SpecProofs

/-! Block-structured facts about `encode`, used to connect kernels to the spec. -/

set_option linter.unusedSectionVars false

namespace VB64

variable [A : Alphabet]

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


/-! ### With or without padding -/

/-- The two encoders under one name, so that the kernels' proofs can cover both. -/
def enc (pad : Bool) : List Byte → List Byte := if pad then encode else encodeRaw

/-- Chars written for `n` bytes. -/
def encCap (pad : Bool) (n : Nat) : Nat := if pad then (n + 2) / 3 * 4 else (4 * n + 2) / 3

theorem enc_full (pad : Bool) (xs : List Byte) (h : xs.length % 3 = 0) : enc pad xs = encode xs := by
  cases pad
  · exact encodeRaw_full xs h
  · rfl

theorem encodeRaw_append : ∀ xs ys : List Byte, xs.length % 3 = 0 →
    encodeRaw (xs ++ ys) = encode xs ++ encodeRaw ys
  | [], ys, _ => by simp [encode]
  | a :: b :: c :: r, ys, h => by
      simp only [List.cons_append, encode, encodeRaw, List.append_assoc]
      rw [encodeRaw_append r ys (by simp at h; omega)]
  | [_], _, h | [_, _], _, h => by simp at h

theorem enc_append (pad : Bool) (xs ys : List Byte) (h : xs.length % 3 = 0) :
    enc pad (xs ++ ys) = encode xs ++ enc pad ys := by
  cases pad
  · exact encodeRaw_append xs ys h
  · exact encode_append xs ys h

theorem encodeRaw_length : ∀ xs : List Byte, (encodeRaw xs).length = (4 * xs.length + 2) / 3
  | a :: b :: c :: r => by
      simp only [encodeRaw, List.length_append, encodeGroup_length, encodeRaw_length r, List.length_cons]
      omega
  | [_, _] | [_] | [] => by simp [encodeRaw, encodeGroup]

theorem enc_length (pad : Bool) (xs : List Byte) : (enc pad xs).length = encCap pad xs.length := by
  cases pad
  · exact encodeRaw_length xs
  · exact encode_length xs

theorem encCap_ge (pad : Bool) (n : Nat) : n / 3 * 4 ≤ encCap pad n := by
  cases pad <;> simp only [encCap, if_true, if_false, Bool.false_eq_true] <;> omega

theorem encCap_le (pad : Bool) (n : Nat) : encCap pad n ≤ (n + 2) / 3 * 4 := by
  cases pad <;> simp only [encCap, if_true, if_false, Bool.false_eq_true] <;> omega

/-- Splitting off whole groups. -/
theorem encCap_add (pad : Bool) (j r : Nat) (h : j % 3 = 0) :
    encCap pad (j + r) = j / 3 * 4 + encCap pad r := by
  cases pad <;> simp only [encCap, if_true, if_false, Bool.false_eq_true] <;> omega

/-! ## Decode -/

def qok (c : Byte) : Bool := (dec6 c).isSome
def qval (c : Byte) : BitVec 6 := (dec6 c).getD 0

def quadBytes (c0 c1 c2 c3 : Byte) : List Byte := bytesOf (qval c0 ++ qval c1 ++ qval c2 ++ qval c3)

/-- Bytes of every full quad, with non-alphabet characters read as 0. -/
def decodeBody : List Byte → List Byte
  | c0 :: c1 :: c2 :: c3 :: r => quadBytes c0 c1 c2 c3 ++ decodeBody r
  | _ => []

theorem bind4 (o0 o1 o2 o3 : Option (BitVec 6)) :
    (o0.bind fun s0 => o1.bind fun s1 => o2.bind fun s2 => o3.bind fun s3 =>
      some (bytesOf (s0 ++ s1 ++ s2 ++ s3))) =
    if o0.isSome && o1.isSome && o2.isSome && o3.isSome then
      some (bytesOf (o0.getD 0 ++ o1.getD 0 ++ o2.getD 0 ++ o3.getD 0)) else none := by
  cases o0 <;> cases o1 <;> cases o2 <;> cases o3 <;> simp

theorem decodeQuad_eq (c0 c1 c2 c3 : Byte) :
    decodeQuad c0 c1 c2 c3 =
      if qok c0 && qok c1 && qok c2 && qok c3 then some (quadBytes c0 c1 c2 c3) else none := by
  simp only [decodeQuad, quadBytes, qok, qval, Option.bind_eq_bind, pure]
  exact bind4 _ _ _ _

@[simp] theorem quadBytes_length (c0 c1 c2 c3 : Byte) : (quadBytes c0 c1 c2 c3).length = 3 := rfl

theorem decodeBody_length : ∀ xs : List Byte, (decodeBody xs).length = xs.length / 4 * 3
  | c0 :: c1 :: c2 :: c3 :: r => by
      simp only [decodeBody, List.length_append, quadBytes_length, decodeBody_length r, List.length_cons]
      omega
  | [] | [_] | [_, _] | [_, _, _] => by simp [decodeBody]

theorem decodeBody_append : ∀ a b : List Byte, a.length % 4 = 0 →
    decodeBody (a ++ b) = decodeBody a ++ decodeBody b
  | [], b, _ => by simp [decodeBody]
  | c0 :: c1 :: c2 :: c3 :: r, b, h => by
      simp only [List.cons_append, decodeBody, List.append_assoc]
      rw [decodeBody_append r b (by simp at h; omega)]
  | [_], _, h | [_, _], _, h | [_, _, _], _, h => by simp at h

theorem decode_mod : ∀ xs : List Byte, xs.length % 4 ≠ 0 → decode xs = none
  | c0 :: c1 :: c2 :: c3 :: x :: r, h => by
      rw [decode_cons4 _ _ _ _ _ (List.cons_ne_nil _ _)]
      have := decode_mod (x :: r) (by simp at h ⊢; omega)
      simp [this]
  | [], h | [_, _, _, _], h => by simp at h
  | [_], _ | [_, _], _ | [_, _, _], _ => by simp [decode]

theorem decode_split : ∀ body : List Byte, body.length % 4 = 0 → ∀ c0 c1 c2 c3 : Byte,
    decode (body ++ [c0, c1, c2, c3]) =
      if body.all qok then (decodeLast c0 c1 c2 c3).map (decodeBody body ++ ·) else none
  | [], _, c0, c1, c2, c3 => by simp [decode, decodeBody]
  | d0 :: d1 :: d2 :: d3 :: r, h, c0, c1, c2, c3 => by
      simp only [List.cons_append]
      rw [decode_cons4 _ _ _ _ _ (by simp), decode_split r (by simp at h; omega), decodeQuad_eq]
      simp only [List.all_cons, decodeBody]
      by_cases a : qok d0 = true <;> by_cases b : qok d1 = true <;> by_cases c : qok d2 = true <;>
        by_cases d : qok d3 = true <;> by_cases e : r.all qok = true <;> simp [a, b, c, d, e]
      rcases decodeLast c0 c1 c2 c3 with _ | l <;> simp
  | [_], h, _, _, _, _ | [_, _], h, _, _, _, _ | [_, _, _], h, _, _, _, _ => by simp at h

def dgrp (xs : List Byte) (i : Nat) : List Byte :=
  quadBytes (xs.getD (4 * i) 0) (xs.getD (4 * i + 1) 0) (xs.getD (4 * i + 2) 0) (xs.getD (4 * i + 3) 0)

theorem decodeBody_getElem : ∀ (xs : List Byte), xs.length % 4 = 0 →
    ∀ i j (h : 3 * i + j < (decodeBody xs).length), j < 3 →
      (decodeBody xs)[3 * i + j] = (dgrp xs i).getD j 0
  | [], _, i, j, h, _ => by simp [decodeBody] at h
  | c0 :: c1 :: c2 :: c3 :: r, hl, i, j, h, hj => by
      simp only [decodeBody]
      cases i with
      | zero =>
        simp only [Nat.mul_zero, Nat.zero_add] at h ⊢
        rw [List.getElem_append_left (by simp; omega)]
        simp only [dgrp, List.getD_eq_getElem?_getD]
        rw [List.getElem?_eq_getElem (by simp; omega)]; simp
      | succ i =>
        have hr : r.length % 4 = 0 := by simp at hl; omega
        rw [List.getElem_append_right (by simp; omega)]
        have e : 3 * (i + 1) + j - (quadBytes c0 c1 c2 c3).length = 3 * i + j := by simp; omega
        simp only [e]
        rw [decodeBody_getElem r hr i j _ hj]
        · simp only [dgrp]; congr 1 <;> simp [Nat.mul_succ, List.getD_cons_succ] <;> rfl
  | [_], hl, _, _, _, _ | [_, _], hl, _, _, _, _ | [_, _, _], hl, _, _, _, _ => by simp at hl

theorem eq_decodeBody_of (xs out : List Byte) (m : Nat) (hx : xs.length = 4 * m)
    (ho : out.length = 3 * m)
    (h : ∀ i < m, ∀ j < 3, ∀ (hp : 3 * i + j < out.length), out[3 * i + j] = (dgrp xs i).getD j 0) :
    out = decodeBody xs := by
  have hl : (decodeBody xs).length = 3 * m := by rw [decodeBody_length, hx]; omega
  apply List.ext_getElem (by omega)
  intro p h1 h2
  have hp : 3 * (p / 3) + p % 3 = p := by omega
  have e1 := h (p / 3) (by omega) (p % 3) (by omega) (by omega)
  have e2 := decodeBody_getElem xs (by omega) (p / 3) (p % 3) (by omega) (by omega)
  simp only [hp] at e1 e2
  rw [e1, e2]

/-! ### Without padding -/

/-- Bytes that `decodeRaw` can produce from `n` chars. -/
def rawCap (n : Nat) : Nat := n / 4 * 3 + (n % 4 - 1)

def dec (pad : Bool) : List Byte → Option (List Byte) := if pad then decode else decodeRaw

/-- Destination bytes a decoder may write for `n` chars. With padding this
    includes up to two bytes that the final quad then discards. -/
def decCap (pad : Bool) (n : Nat) : Nat := if pad then n / 4 * 3 else rawCap n

theorem decCap_ge (pad : Bool) (n : Nat) : n / 4 * 3 ≤ decCap pad n := by
  cases pad <;> simp only [decCap, rawCap, if_true, if_false, Bool.false_eq_true] <;> omega

theorem decodeRaw_split : ∀ body t : List Byte, body.length % 4 = 0 →
    decodeRaw (body ++ t) = if body.all qok then (decodeRaw t).map (decodeBody body ++ ·) else none
  | [], t, _ => by simp [decodeBody]
  | d0 :: d1 :: d2 :: d3 :: r, t, h => by
      simp only [List.cons_append, decodeRaw]
      rw [decodeRaw_split r t (by simp at h; omega), decodeQuad_eq]
      simp only [List.all_cons, decodeBody]
      by_cases a : qok d0 = true <;> by_cases b : qok d1 = true <;> by_cases c : qok d2 = true <;>
        by_cases d : qok d3 = true <;> by_cases e : r.all qok = true <;> simp [a, b, c, d, e]
      rcases decodeRaw t with _ | l <;> simp
  | [_], _, h | [_, _], _, h | [_, _, _], _, h => by simp at h

/-- The one byte that two leftover chars carry. -/
def two (c0 c1 : Byte) : List Byte := (quadBytes c0 c1 padChar padChar).take 1
/-- The two bytes that three leftover chars carry. -/
def three (c0 c1 c2 : Byte) : List Byte := (quadBytes c0 c1 c2 padChar).take 2

theorem qval_pad : qval padChar = 0 := by simp [qval, dec6_pad]

theorem decodeRaw_two_eq (c0 c1 : Byte) : decodeRaw [c0, c1] =
    if qok c0 && qok c1 && decide ((qval c1).extractLsb' 0 4 = 0) then some (two c0 c1) else none := by
  cases h0 : dec6 c0 <;> cases h1 : dec6 c1 <;>
    simp [decodeRaw, two, quadBytes, qok, qval, dec6_pad, h0, h1]

theorem decodeRaw_three_eq (c0 c1 c2 : Byte) : decodeRaw [c0, c1, c2] =
    if qok c0 && qok c1 && qok c2 && decide ((qval c2).extractLsb' 0 2 = 0) then some (three c0 c1 c2)
    else none := by
  cases h0 : dec6 c0 <;> cases h1 : dec6 c1 <;> cases h2 : dec6 c2 <;>
    simp [decodeRaw, three, quadBytes, qok, qval, dec6_pad, h0, h1, h2]

end VB64
