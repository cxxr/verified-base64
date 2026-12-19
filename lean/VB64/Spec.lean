/-
  Trusted specification of strict RFC 4648 base64: both alphabets (§4 and
  §5), with padding (`encode`, `decode`) and without (`encodeRaw`,
  `decodeRaw`). Everything else in the project is proven against this file,
  so it is written to be read, not to be fast.
-/

namespace VB64

abbrev Byte := BitVec 8

def byteOfChar (c : Char) : Byte := BitVec.ofNat 8 c.toNat

/-- The two RFC 4648 alphabets. They differ only in their last two characters. -/
class inductive Alphabet
  | std
  | url

/-- RFC 4648 Table 1 (`std`) and Table 2 (`url`). -/
def alphabet [A : Alphabet] : List Byte :=
  ("ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789" ++
    match A with | .std => "+/" | .url => "-_").toList.map byteOfChar

def padChar : Byte := byteOfChar '='

variable [Alphabet]

def enc6 (v : BitVec 6) : Byte := alphabet.getD v.toNat 0

/-- The sextet a character encodes, if it is in the alphabet. -/
def dec6 (c : Byte) : Option (BitVec 6) :=
  (alphabet.idxOf? c).map (BitVec.ofNat 6)

/-- The four sextets of a 24-bit group, most significant first. -/
def sextets (w : BitVec 24) : BitVec 6 × BitVec 6 × BitVec 6 × BitVec 6 :=
  (w.extractLsb' 18 6, w.extractLsb' 12 6, w.extractLsb' 6 6, w.extractLsb' 0 6)

def group (a b c : Byte) : BitVec 24 := a ++ b ++ c

def encodeGroup (a b c : Byte) : List Byte :=
  let (s0, s1, s2, s3) := sextets (group a b c)
  [enc6 s0, enc6 s1, enc6 s2, enc6 s3]

def encode : List Byte → List Byte
  | a :: b :: c :: rest => encodeGroup a b c ++ encode rest
  | [a, b] => (encodeGroup a b 0).take 3 ++ [padChar]
  | [a] => (encodeGroup a 0 0).take 2 ++ [padChar, padChar]
  | [] => []

def bytesOf (w : BitVec 24) : List Byte :=
  [w.extractLsb' 16 8, w.extractLsb' 8 8, w.extractLsb' 0 8]

/-- Decode a quad with no padding. -/
def decodeQuad (c0 c1 c2 c3 : Byte) : Option (List Byte) := do
  let s0 ← dec6 c0; let s1 ← dec6 c1; let s2 ← dec6 c2; let s3 ← dec6 c3
  pure (bytesOf (s0 ++ s1 ++ s2 ++ s3))

/-- Decode a final quad, which may carry one or two `=`. Unused bits must be
    zero, so every byte string has exactly one accepted encoding. -/
def decodeLast (c0 c1 c2 c3 : Byte) : Option (List Byte) :=
  if c3 = padChar then
    if c2 = padChar then do
      let s0 ← dec6 c0; let s1 ← dec6 c1
      if s1.extractLsb' 0 4 = 0 then pure ((bytesOf (s0 ++ s1 ++ (0 : BitVec 6) ++ (0 : BitVec 6))).take 1) else none
    else do
      let s0 ← dec6 c0; let s1 ← dec6 c1; let s2 ← dec6 c2
      if s2.extractLsb' 0 2 = 0 then pure ((bytesOf (s0 ++ s1 ++ s2 ++ (0 : BitVec 6))).take 2) else none
  else decodeQuad c0 c1 c2 c3

def decode : List Byte → Option (List Byte)
  | [] => some []
  | [c0, c1, c2, c3] => decodeLast c0 c1 c2 c3
  | c0 :: c1 :: c2 :: c3 :: rest@(_ :: _) => do
      let q ← decodeQuad c0 c1 c2 c3
      let r ← decode rest
      pure (q ++ r)
  | _ => none

/-! ## Without padding (§3.2)

JWTs use this form with the `url` alphabet (RFC 7515 §2). -/

def encodeRaw : List Byte → List Byte
  | a :: b :: c :: rest => encodeGroup a b c ++ encodeRaw rest
  | [a, b] => (encodeGroup a b 0).take 3
  | [a] => (encodeGroup a 0 0).take 2
  | [] => []

/-- Two or three leftover chars carry one or two bytes. Unused bits must be
    zero, and `=` is an error like any other char outside the alphabet. -/
def decodeRaw : List Byte → Option (List Byte)
  | c0 :: c1 :: c2 :: c3 :: rest => do
      let q ← decodeQuad c0 c1 c2 c3
      let r ← decodeRaw rest
      pure (q ++ r)
  | [c0, c1, c2] => do
      let s0 ← dec6 c0; let s1 ← dec6 c1; let s2 ← dec6 c2
      if s2.extractLsb' 0 2 = 0 then pure ((bytesOf (s0 ++ s1 ++ s2 ++ (0 : BitVec 6))).take 2) else none
  | [c0, c1] => do
      let s0 ← dec6 c0; let s1 ← dec6 c1
      if s1.extractLsb' 0 4 = 0 then pure ((bytesOf (s0 ++ s1 ++ (0 : BitVec 6) ++ (0 : BitVec 6))).take 1) else none
  | [_] => none
  | [] => some []

end VB64
