import VB64.SpecProofs

/-!
# A second reading of RFC 4648

`Spec.lean` works on groups of three bytes, which is close to how the routines
work. A mistake shared by both would go unnoticed. Here is the encoding once
more, from the RFC's wording: concatenate the bits of the bytes, cut them into
groups of six, add zero bits on the right and look each group up. The theorems
say that `encode` and `encodeRaw` compute this, and that the decoders accept
exactly these strings and invert them. Test vectors from RFC 4648 §10 and
RFC 7515 appendix C are at the end.
-/

namespace VB64.Rfc

/-- The bits of a byte, most significant first. -/
def bits (b : Byte) : List Bool :=
  [b.getLsbD 7, b.getLsbD 6, b.getLsbD 5, b.getLsbD 4, b.getLsbD 3, b.getLsbD 2, b.getLsbD 1, b.getLsbD 0]

def value (bs : List Bool) : Nat := bs.foldl (fun n b => 2 * n + b.toNat) 0

/-- Tables 1 and 2 as arithmetic on character codes. -/
def char (A : Alphabet) (n : Nat) : Byte :=
  BitVec.ofNat 8 <|
    if n < 26 then 'A'.toNat + n
    else if n < 52 then 'a'.toNat + (n - 26)
    else if n < 62 then '0'.toNat + (n - 52)
    else match A, n with
      | .std, 62 => '+'.toNat
      | .std, _ => '/'.toNat
      | .url, 62 => '-'.toNat
      | .url, _ => '_'.toNat

/-- One character per six bits, with zero bits added on the right of the last group. -/
def chars (A : Alphabet) : List Bool → List Byte
  | a :: b :: c :: d :: e :: f :: rest => char A (value [a, b, c, d, e, f]) :: chars A rest
  | [] => []
  | rest => [char A (value ((rest ++ List.replicate 6 false).take 6))]

def unpadded (A : Alphabet) (xs : List Byte) : List Byte := chars A (xs.flatMap bits)

/-- `=` fills the last quantum up to four characters. -/
def padded (A : Alphabet) (xs : List Byte) : List Byte :=
  unpadded A xs ++ List.replicate ((3 - xs.length % 3) % 3) (byteOfChar '=')

theorem enc6_eq (A : Alphabet) : ∀ v : BitVec 6, enc6 v = char A v.toNat := by cases A <;> decide

theorem value6 : ∀ a b c d e f : Bool,
    value [a, b, c, d, e, f] = (BitVec.ofBool a ++ BitVec.ofBool b ++ BitVec.ofBool c ++ BitVec.ofBool d ++
      BitVec.ofBool e ++ BitVec.ofBool f : BitVec 6).toNat := by decide

theorem enc6_bits (A : Alphabet) (v : BitVec 6) (a b c d e f : Bool)
    (h : v = (BitVec.ofBool a ++ BitVec.ofBool b ++ BitVec.ofBool c ++ BitVec.ofBool d ++
      BitVec.ofBool e ++ BitVec.ofBool f : BitVec 6)) : enc6 v = char A (value [a, b, c, d, e, f]) := by
  rw [enc6_eq, value6, h]

/-- `encodeRaw` is the RFC's encoding without padding. -/
theorem encodeRaw_eq (A : Alphabet) : ∀ xs, encodeRaw xs = unpadded A xs
  | a :: b :: c :: r => by
      have ih := encodeRaw_eq A r
      simp only [unpadded] at ih
      simp only [unpadded, List.flatMap_cons, bits, List.cons_append, List.nil_append, chars, encodeRaw,
        encodeGroup, sextets, ih, List.cons.injEq]
      refine ⟨?_, ?_, ?_, ?_, trivial⟩ <;> apply enc6_bits <;> simp only [group] <;> bv_decide
  | [a, b] => by
      simp only [unpadded, List.flatMap_cons, List.flatMap_nil, bits, List.cons_append, List.nil_append, chars,
        encodeRaw, encodeGroup, sextets, List.cons.injEq, List.take, List.replicate]
      refine ⟨?_, ?_, ?_, trivial⟩ <;> apply enc6_bits <;> simp only [group] <;> bv_decide
  | [a] => by
      simp only [unpadded, List.flatMap_cons, List.flatMap_nil, bits, List.cons_append, List.nil_append, chars,
        encodeRaw, encodeGroup, sextets, List.cons.injEq, List.take, List.replicate]
      refine ⟨?_, ?_, trivial⟩ <;> apply enc6_bits <;> simp only [group] <;> bv_decide
  | [] => rfl

/-- `encode` is the RFC's encoding with padding. -/
theorem encode_eq (A : Alphabet) : ∀ xs, encode xs = padded A xs
  | a :: b :: c :: r => by
      have h : (3 - (a :: b :: c :: r).length % 3) % 3 = (3 - r.length % 3) % 3 := by
        simp only [List.length_cons]; omega
      rw [encode_cons3, encode_eq A r, padded, padded, h, ← encodeRaw_eq, ← encodeRaw_eq]
      simp [encodeRaw]
  | [a, b] => by simp [padded, ← encodeRaw_eq, encode, encodeRaw]; decide
  | [a] => by simp [padded, ← encodeRaw_eq, encode, encodeRaw, List.replicate]; decide
  | [] => rfl

/-- `decode` accepts exactly the padded encodings and inverts them. -/
theorem decode_iff (A : Alphabet) (ys xs) : decode ys = some xs ↔ ys = padded A xs := by
  rw [← encode_eq]
  exact ⟨fun h => (encode_decode ys xs h).symm, fun h => h ▸ decode_encode xs⟩

/-- `decodeRaw` accepts exactly the unpadded encodings and inverts them. -/
theorem decodeRaw_iff (A : Alphabet) (ys xs) : decodeRaw ys = some xs ↔ ys = unpadded A xs := by
  rw [← encodeRaw_eq]
  exact ⟨fun h => (encodeRaw_decodeRaw ys xs h).symm, fun h => h ▸ decodeRaw_encodeRaw xs⟩

/-! ## Test vectors -/

private def ascii (s : String) : List Byte := s.toList.map byteOfChar

-- RFC 4648 §10.
example : [("", ""), ("f", "Zg=="), ("fo", "Zm8="), ("foo", "Zm9v"), ("foob", "Zm9vYg=="), ("fooba", "Zm9vYmE="),
    ("foobar", "Zm9vYmFy")].all (fun (x, y) => @encode .std (ascii x) == ascii y) = true := by decide +kernel
example : [("", ""), ("f", "Zg"), ("fo", "Zm8"), ("foo", "Zm9v"), ("foob", "Zm9vYg"), ("fooba", "Zm9vYmE"),
    ("foobar", "Zm9vYmFy")].all (fun (x, y) => @encodeRaw .url (ascii x) == ascii y) = true := by decide +kernel
-- The two characters in which the alphabets differ. The second vector is RFC 7515 appendix C.
example : @encode .std [0xfb, 0xff, 0xbf] = ascii "+/+/" := by decide +kernel
example : @encodeRaw .url [3, 236, 255, 224, 193] = ascii "A-z_4ME" := by decide +kernel

-- Refused: nonzero unused bits, missing or extra padding, the other alphabet and a line break.
example (A : Alphabet) : decode (ascii "Zh==") = none := by
  simp only [show ascii "Zh==" = [0x5a, 0x68, 0x3d, 0x3d] by decide, decode]; cases A <;> decide +kernel
example (A : Alphabet) : decode (ascii "Zm9=") = none := by
  simp only [show ascii "Zm9=" = [0x5a, 0x6d, 0x39, 0x3d] by decide, decode]; cases A <;> decide +kernel
example (A : Alphabet) : decode (ascii "Zg") = none := by
  simp only [show ascii "Zg" = [0x5a, 0x67] by decide, decode]
example (A : Alphabet) : decode (ascii "Zm9v\n") = none := by
  simp only [show ascii "Zm9v\n" = [0x5a, 0x6d, 0x39, 0x76, 0x0a] by decide, decode]; simp
example : @decode .std (ascii "-_-_") = none := by
  simp only [show ascii "-_-_" = [0x2d, 0x5f, 0x2d, 0x5f] by decide, decode]; decide +kernel
example : ["Zh", "Zm9", "Z", "Zg==", "Zm9v\n", "+/+/"].all
    (fun s => @decodeRaw .url (ascii s) == none) = true := by decide +kernel

end VB64.Rfc
