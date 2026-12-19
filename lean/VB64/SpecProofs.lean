import VB64.Spec
import Std.Tactic.BVDecide

/-!
Properties of the specification itself:

* `decode_encode`: decoding inverts encoding.
* `encode_decode`: decoding only accepts canonical input, so every byte string
  has exactly one accepted encoding (no malleability through padding, stray
  bits or non-alphabet characters).
* `decodeRaw_encodeRaw`, `encodeRaw_decodeRaw`: the same without padding.

Every statement holds for both alphabets.
-/

set_option linter.unusedSectionVars false

namespace VB64

variable [A : Alphabet]

/-- `decide` for a statement about either alphabet. -/
macro "decide_alphabet" : tactic => `(tactic| (cases ‹Alphabet› <;> decide))

theorem dec6_enc6 : ∀ v : BitVec 6, dec6 (enc6 v) = some v := by decide_alphabet

theorem enc6_of_dec6 : ∀ c : Byte, ∀ v, dec6 c = some v → enc6 v = c := by
  decide_alphabet

theorem dec6_pad : dec6 padChar = none := by decide_alphabet

theorem enc6_ne_pad : ∀ v : BitVec 6, enc6 v ≠ padChar := by decide_alphabet

theorem bytesOf_group (a b c : Byte) :
    bytesOf (group a b c) = [a, b, c] := by
  simp only [bytesOf, group, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_⟩ <;> bv_decide

theorem sextets_concat (w : BitVec 24) :
    (sextets w).1 ++ (sextets w).2.1 ++ (sextets w).2.2.1 ++ (sextets w).2.2.2 = w := by
  simp only [sextets]; bv_decide

theorem decodeQuad_encodeGroup (a b c : Byte) :
    decodeQuad (enc6 (sextets (group a b c)).1) (enc6 (sextets (group a b c)).2.1)
      (enc6 (sextets (group a b c)).2.2.1) (enc6 (sextets (group a b c)).2.2.2) = some [a, b, c] := by
  simp only [decodeQuad, dec6_enc6, Option.bind_eq_bind, Option.bind_some, pure,
    sextets_concat, bytesOf_group]

theorem encode_cons3 (a b c : Byte) (r : List Byte) :
    encode (a :: b :: c :: r) = encodeGroup a b c ++ encode r := by
  simp [encode]

theorem encode_ne_nil : ∀ r : List Byte, r ≠ [] → encode r ≠ []
  | a :: b :: c :: r, _ => by simp [encode, encodeGroup]
  | [a, b], _ => by simp [encode]
  | [a], _ => by simp [encode]

theorem decode_cons4 (c0 c1 c2 c3 : Byte) (r : List Byte) (h : r ≠ []) :
    decode (c0 :: c1 :: c2 :: c3 :: r) =
      (do let q ← decodeQuad c0 c1 c2 c3; let r ← decode r; pure (q ++ r)) := by
  cases r with
  | nil => contradiction
  | cons _ _ => simp [decode]

theorem decode_encode : ∀ xs : List Byte, decode (encode xs) = some xs
  | [] => by simp [encode, decode]
  | [a] => by
      simp only [encode, encodeGroup, List.take, List.cons_append, List.nil_append, decode,
        decodeLast, ite_eq_left_iff]
      have hpad : enc6 (sextets (group a 0 0)).2.1 ≠ padChar := enc6_ne_pad _
      simp only [dec6_enc6, Option.bind_eq_bind, Option.bind_some, pure]
      have : (sextets (group a 0 0)).2.1.extractLsb' 0 4 = 0 := by
        simp only [sextets, group]; bv_decide
      simp only [this, ite_true, Option.some.injEq]
      simp only [bytesOf, sextets, group, List.take, List.cons.injEq, and_true]
      bv_decide
  | [a, b] => by
      simp only [encode, encodeGroup, List.take, List.cons_append, List.nil_append, decode,
        decodeLast, ite_eq_left_iff, enc6_ne_pad, ite_false]
      simp only [dec6_enc6, Option.bind_eq_bind, Option.bind_some, pure]
      have : (sextets (group a b 0)).2.2.1.extractLsb' 0 2 = 0 := by
        simp only [sextets, group]; bv_decide
      simp only [this, ite_true, Option.some.injEq]
      simp only [bytesOf, sextets, group, List.take, List.cons.injEq, and_true]
      refine ⟨?_, ?_⟩ <;> bv_decide
  | a :: b :: c :: r => by
      rw [encode_cons3]
      by_cases hr : r = []
      · subst hr
        simp only [encode, encodeGroup, List.append_nil, decode, decodeLast, enc6_ne_pad,
          ite_false]
        exact decodeQuad_encodeGroup a b c
      · have ih := decode_encode r
        obtain ⟨e0, e1, e2, e3, he⟩ : ∃ e0 e1 e2 e3, encodeGroup a b c = [e0, e1, e2, e3] :=
          ⟨_, _, _, _, rfl⟩
        rw [he, List.cons_append, List.cons_append, List.cons_append, List.cons_append,
          List.nil_append, decode_cons4 _ _ _ _ _ (encode_ne_nil r hr)]
        simp only [encodeGroup, List.cons.injEq] at he
        obtain ⟨rfl, rfl, rfl, rfl, -⟩ := he
        rw [decodeQuad_encodeGroup, ih]
        rfl

theorem encodeGroup_of_decodeQuad {c0 c1 c2 c3 : Byte} {q : List Byte}
    (h : decodeQuad c0 c1 c2 c3 = some q) :
    ∃ a b c, q = [a, b, c] ∧ encodeGroup a b c = [c0, c1, c2, c3] := by
  simp only [decodeQuad, Option.bind_eq_bind, pure] at h
  cases h0 : dec6 c0 <;> cases h1 : dec6 c1 <;> cases h2 : dec6 c2 <;> cases h3 : dec6 c3 <;>
    simp_all [Option.bind]
  rename_i s0 s1 s2 s3
  refine ⟨_, _, _, h.symm, ?_⟩
  simp only [encodeGroup, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← enc6_of_dec6 _ _ h0]; congr 1; simp only [sextets, group]; bv_decide
  · rw [← enc6_of_dec6 _ _ h1]; congr 1; simp only [sextets, group]; bv_decide
  · rw [← enc6_of_dec6 _ _ h2]; congr 1; simp only [sextets, group]; bv_decide
  · rw [← enc6_of_dec6 _ _ h3]; congr 1; simp only [sextets, group]; bv_decide

theorem encode_decodeLast {c0 c1 c2 c3 : Byte} {q : List Byte}
    (h : decodeLast c0 c1 c2 c3 = some q) : encode q = [c0, c1, c2, c3] := by
  unfold decodeLast at h
  split at h
  · rename_i hc3
    split at h
    · rename_i hc2
      simp only [Option.bind_eq_bind, pure] at h
      cases h0 : dec6 c0 <;> cases h1 : dec6 c1 <;> simp_all [Option.bind]
      rename_i s0 s1
      obtain ⟨hz, rfl⟩ := h
      simp only [bytesOf, List.take, encode, encodeGroup, List.cons_append, List.nil_append,
        List.cons.injEq, and_true]
      refine ⟨?_, ?_⟩
      · rw [← enc6_of_dec6 _ _ h0]; congr 1; simp only [sextets, group]; bv_decide
      · rw [← enc6_of_dec6 _ _ h1]; congr 1; simp only [sextets, group]; bv_decide
    · rename_i hc2
      simp only [Option.bind_eq_bind, pure] at h
      cases h0 : dec6 c0 <;> cases h1 : dec6 c1 <;> cases h2 : dec6 c2 <;> simp_all [Option.bind]
      rename_i s0 s1 s2
      obtain ⟨hz, rfl⟩ := h
      simp only [bytesOf, List.take, encode, encodeGroup, List.cons_append, List.nil_append,
        List.cons.injEq, and_true]
      refine ⟨?_, ?_, ?_⟩
      · rw [← enc6_of_dec6 _ _ h0]; congr 1; simp only [sextets, group]; bv_decide
      · rw [← enc6_of_dec6 _ _ h1]; congr 1; simp only [sextets, group]; bv_decide
      · rw [← enc6_of_dec6 _ _ h2]; congr 1; simp only [sextets, group]; bv_decide
  · obtain ⟨a, b, c, rfl, he⟩ := encodeGroup_of_decodeQuad h
    simpa [encode] using he

theorem encode_decode : ∀ ys xs : List Byte, decode ys = some xs → encode xs = ys
  | [], xs, h => by simp [decode] at h; subst h; rfl
  | [c0, c1, c2, c3], xs, h => by simp only [decode] at h; exact encode_decodeLast h
  | c0 :: c1 :: c2 :: c3 :: x :: r, xs, h => by
      rw [decode_cons4 _ _ _ _ _ (List.cons_ne_nil _ _)] at h
      simp only [Option.bind_eq_bind, pure] at h
      cases hq : decodeQuad c0 c1 c2 c3 with
      | none => simp [hq] at h
      | some q =>
        cases hr : decode (x :: r) with
        | none => simp [hq, hr] at h
        | some rs =>
          simp only [hq, hr, Option.bind_some, Option.some.injEq] at h
          subst h
          obtain ⟨a, b, c, rfl, he⟩ := encodeGroup_of_decodeQuad hq
          rw [List.cons_append, List.cons_append, List.cons_append, List.nil_append, encode_cons3,
            he, encode_decode (x :: r) rs hr]
          rfl
  | [_], _, h | [_, _], _, h | [_, _, _], _, h => by simp [decode] at h

/-- Exactly one encoding is accepted for each byte string. -/
theorem decode_injective {ys ys' xs : List Byte}
    (h : decode ys = some xs) (h' : decode ys' = some xs) : ys = ys' := by
  rw [← encode_decode _ _ h, ← encode_decode _ _ h']

/-! ## Without padding -/

theorem decodeRaw_two (c0 c1 : Byte) : decodeRaw [c0, c1] = decodeLast c0 c1 padChar padChar := by
  simp [decodeRaw, decodeLast]

theorem decodeRaw_three (c0 c1 c2 : Byte) :
    decodeRaw [c0, c1, c2] = if c2 = padChar then none else decodeLast c0 c1 c2 padChar := by
  by_cases h : c2 = padChar
  · subst h; cases h0 : dec6 c0 <;> cases h1 : dec6 c1 <;> simp [decodeRaw, dec6_pad, h0, h1]
  · simp [decodeRaw, decodeLast, h]

theorem encodeRaw_full : ∀ xs : List Byte, xs.length % 3 = 0 → encodeRaw xs = encode xs
  | [], _ => rfl
  | a :: b :: c :: r, h => by simp only [encodeRaw, encode]; rw [encodeRaw_full r (by simp at h; omega)]
  | [_], h | [_, _], h => by simp at h

theorem decodeRaw_encodeRaw : ∀ xs : List Byte, decodeRaw (encodeRaw xs) = some xs
  | [] => rfl
  | [a] => by
      have := decode_encode [a]
      simp only [encode, encodeGroup, List.take, List.cons_append, List.nil_append, decode] at this
      simpa only [encodeRaw, encodeGroup, List.take, decodeRaw_two] using this
  | [a, b] => by
      have := decode_encode [a, b]
      simp only [encode, encodeGroup, List.take, List.cons_append, List.nil_append, decode] at this
      simpa only [encodeRaw, encodeGroup, List.take, decodeRaw_three, enc6_ne_pad, if_false] using this
  | a :: b :: c :: r => by
      have hq := decodeQuad_encodeGroup a b c
      simp only [encodeRaw, encodeGroup, List.cons_append, List.nil_append, decodeRaw]
      rw [hq, decodeRaw_encodeRaw r]; rfl

theorem encodeRaw_decodeRaw : ∀ ys xs : List Byte, decodeRaw ys = some xs → encodeRaw xs = ys
  | [], xs, h => by simp [decodeRaw] at h; subst h; rfl
  | [_], _, h => by simp [decodeRaw] at h
  | [c0, c1], xs, h => by
      rw [decodeRaw_two] at h
      have hl := encode_decodeLast h
      match xs, hl with
      | [a], hl => simp only [encode, encodeGroup, List.take, List.cons_append, List.nil_append, List.cons.injEq] at hl
                   simp only [encodeRaw, encodeGroup, List.take]; rw [hl.1, hl.2.1]
      | [a, b], hl => simp [encode, encodeGroup, enc6_ne_pad] at hl
      | a :: b :: c :: r, hl => simp [encode, encodeGroup, enc6_ne_pad] at hl
  | [c0, c1, c2], xs, h => by
      rw [decodeRaw_three] at h
      split at h
      · cases h
      · rename_i hc
        have hl := encode_decodeLast h
        match xs, hl with
        | [a], hl => simp [encode, encodeGroup, Ne.symm hc] at hl
        | [a, b], hl => simp only [encode, encodeGroup, List.take, List.cons_append, List.nil_append, List.cons.injEq] at hl
                        simp only [encodeRaw, encodeGroup, List.take]; rw [hl.1, hl.2.1, hl.2.2.1]
        | a :: b :: c :: r, hl => simp [encode, encodeGroup, enc6_ne_pad] at hl
  | c0 :: c1 :: c2 :: c3 :: r, xs, h => by
      simp only [decodeRaw, Option.bind_eq_bind, pure] at h
      cases hq : decodeQuad c0 c1 c2 c3 with
      | none => simp [hq] at h
      | some q =>
        cases hr : decodeRaw r with
        | none => simp [hq, hr] at h
        | some rs =>
          simp only [hq, hr, Option.bind_some, Option.some.injEq] at h
          subst h
          obtain ⟨a, b, c, rfl, he⟩ := encodeGroup_of_decodeQuad hq
          simp only [List.cons_append, List.nil_append, encodeRaw]
          rw [he, encodeRaw_decodeRaw r rs hr]; rfl

theorem decodeRaw_injective {ys ys' xs : List Byte}
    (h : decodeRaw ys = some xs) (h' : decodeRaw ys' = some xs) : ys = ys' := by
  rw [← encodeRaw_decodeRaw _ _ h, ← encodeRaw_decodeRaw _ _ h']

end VB64
