import VB64.SpecBlocks
import VB64.MemLemmas

/-!
# Decode lemmas shared by the ISA proofs

ISA-independent facts: packing four sextets into three bytes, and the final
quad's padding and error logic against `decodeLast`. The AArch64, x86-64 and
ARMv7 decode proofs all use them.
-/

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace VB64

variable [A : Alphabet]

theorem pack0 (a b c d : BitVec 6) :
    ((a.setWidth 8 <<< 2) ||| (b.setWidth 8 >>> 4)) = (bytesOf (a ++ b ++ c ++ d)).getD 0 0 := by
  simp only [bytesOf, List.getD_cons_zero]; bv_decide
theorem pack1 (a b c d : BitVec 6) :
    ((b.setWidth 8 <<< 4) ||| (c.setWidth 8 >>> 2)) = (bytesOf (a ++ b ++ c ++ d)).getD 1 0 := by
  simp only [bytesOf, List.getD_cons_succ, List.getD_cons_zero]; bv_decide
theorem pack2 (a b c d : BitVec 6) :
    ((c.setWidth 8 <<< 6) ||| d.setWidth 8) = (bytesOf (a ++ b ++ c ++ d)).getD 2 0 := by
  simp only [bytesOf, List.getD_cons_succ, List.getD_cons_zero]; bv_decide

theorem pack_quad (a b c d : BitVec 6) :
    let g := ((((((0 : BitVec 64) <<< 6 ||| a.setWidth 64) <<< 6) ||| b.setWidth 64) <<< 6 |||
      c.setWidth 64) <<< 6) ||| d.setWidth 64
    leBytes (g >>> 16) 1 ++ leBytes (g >>> 8) 1 ++ leBytes g 1 = bytesOf (a ++ b ++ c ++ d) := by
  simp only [leBytes, List.ofFn_succ, List.ofFn_zero, bytesOf, List.cons_append, List.nil_append,
    List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_⟩ <;> bv_decide

def clsErr (c : Byte) : BitVec 64 := if qok c then 0 else BitVec.allOnes 64

def padMask (c : Byte) : BitVec 64 := if c = padChar then BitVec.allOnes 64 else 0

/-- The final quad's outcome, as functions of its four chars. -/
def lastP3 (c3 : Byte) : BitVec 64 := padMask c3
def lastP2 (c2 c3 : Byte) : BitVec 64 := padMask c3 &&& padMask c2
def lastM2 (c2 c3 : Byte) : BitVec 64 := (qval c2).setWidth 64 &&& ~~~(lastP2 c2 c3)
def lastM3 (c3 : Byte) : BitVec 64 := (qval c3).setWidth 64 &&& ~~~(lastP3 c3)
def lastGroup (c0 c1 c2 c3 : Byte) : BitVec 64 :=
  (((((0 : BitVec 64) <<< 6 ||| (qval c0).setWidth 64) <<< 6 ||| (qval c1).setWidth 64) <<< 6 |||
    lastM2 c2 c3) <<< 6) ||| lastM3 c3
def lastErr (c0 c1 c2 c3 : Byte) : BitVec 64 :=
  clsErr c0 ||| clsErr c1 ||| (clsErr c2 &&& ~~~(lastP2 c2 c3)) ||| (clsErr c3 &&& ~~~(lastP3 c3)) |||
    ((qval c1).setWidth 64 &&& 15 &&& lastP2 c2 c3) ||| (lastM2 c2 c3 &&& 3 &&& lastP3 c3)

/-! ## The final quad against `decodeLast` -/

def lastBytes (c0 c1 c2 c3 : Byte) : List Byte :=
  leBytes (lastGroup c0 c1 c2 c3 >>> 16) 1 ++ leBytes (lastGroup c0 c1 c2 c3 >>> 8) 1 ++
    leBytes (lastGroup c0 c1 c2 c3) 1

theorem dec6_some {c : Byte} (h : qok c = true) : dec6 c = some (qval c) := by
  simp only [qok, qval] at *; cases e : dec6 c <;> simp_all
theorem dec6_none {c : Byte} (h : qok c = false) : dec6 c = none := by
  simp only [qok] at h; cases e : dec6 c <;> simp_all
theorem qok_pad : qok padChar = false := by simp [qok, dec6_pad]
theorem clsErr_ok {c : Byte} (h : qok c = true) : clsErr c = 0 := by simp [clsErr, h]
theorem clsErr_bad {c : Byte} (h : qok c = false) : clsErr c = BitVec.allOnes 64 := by simp [clsErr, h]

def m2Of (c2 c3 : Byte) : BitVec 6 := if c3 = padChar ∧ c2 = padChar then 0 else qval c2
def m3Of (c3 : Byte) : BitVec 6 := if c3 = padChar then 0 else qval c3

theorem lastM2_eq (c2 c3 : Byte) : lastM2 c2 c3 = (m2Of c2 c3).setWidth 64 := by
  unfold lastM2 lastP2 padMask m2Of
  by_cases h3 : c3 = padChar <;> by_cases h2 : c2 = padChar <;> simp [h3, h2] <;> bv_decide
theorem lastM3_eq (c3 : Byte) : lastM3 c3 = (m3Of c3).setWidth 64 := by
  unfold lastM3 lastP3 padMask m3Of
  by_cases h3 : c3 = padChar <;> simp [h3] <;> bv_decide

theorem lastBytes_eq (c0 c1 c2 c3 : Byte) :
    lastBytes c0 c1 c2 c3 = bytesOf (qval c0 ++ qval c1 ++ m2Of c2 c3 ++ m3Of c3) := by
  have := pack_quad (qval c0) (qval c1) (m2Of c2 c3) (m3Of c3)
  simp only at this
  rw [← this, lastBytes, lastGroup, lastM2_eq, lastM3_eq]

theorem low4 (v : BitVec 6) : (v.setWidth 64 &&& 15 = 0) ↔ v.extractLsb' 0 4 = 0 := by
  constructor <;> intro h <;> bv_decide
theorem low2 (v : BitVec 6) : (v.setWidth 64 &&& 3 = 0) ↔ v.extractLsb' 0 2 = 0 := by
  constructor <;> intro h <;> bv_decide

theorem or_eq_zero {a b : BitVec 64} : a ||| b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h; constructor <;> bv_decide
  · rintro ⟨rfl, rfl⟩; simp

/-- Everything the final quad's code computes agrees with `decodeLast`. -/
theorem last_spec (c0 c1 c2 c3 : Byte) :
    (lastErr c0 c1 c2 c3 = 0 ↔ (decodeLast c0 c1 c2 c3).isSome) ∧
    ∀ out, decodeLast c0 c1 c2 c3 = some out →
      out <+: lastBytes c0 c1 c2 c3 ∧
      BitVec.ofNat 64 out.length = 3 + lastP3 c3 + lastP2 c2 c3 := by
  rw [lastBytes_eq]
  by_cases h3 : c3 = padChar <;> by_cases h2 : c2 = padChar
  · -- `xy==`
    subst h3 h2
    have hm2 : m2Of padChar padChar = 0 := by simp [m2Of]
    have hm3 : m3Of padChar = 0 := by simp [m3Of]
    simp only [lastErr, lastP2, lastP3, lastM2, padMask, if_true, decodeLast, clsErr_bad qok_pad, hm2, hm3,
      BitVec.and_allOnes, BitVec.not_allOnes, BitVec.and_zero, BitVec.or_zero, Option.bind_eq_bind]
    cases q0 : qok c0 <;> cases q1 : qok c1 <;>
      simp only [clsErr_ok, clsErr_bad, q0, q1, dec6_some, dec6_none, Option.bind_none, Option.bind_some,
        Option.isSome_none, BitVec.zero_or]
    · refine ⟨?_, fun out h => by cases h⟩
      simp only [Bool.false_eq_true, iff_false]; bv_decide
    · refine ⟨?_, fun out h => by cases h⟩
      simp only [Bool.false_eq_true, iff_false]; bv_decide
    · refine ⟨?_, fun out h => by cases h⟩
      simp only [Bool.false_eq_true, iff_false]; bv_decide
    · by_cases hz : (qval c1).extractLsb' 0 4 = 0
      · have hl := (low4 (qval c1)).mpr hz
        simp only [hz, if_true, pure, Option.isSome_some, iff_true, Option.some.injEq]
        refine ⟨by bv_decide, ?_⟩
        rintro out rfl
        exact ⟨List.take_prefix _ _, by simp [bytesOf] <;> decide⟩
      · simp only [hz, if_false, Option.isSome_none, Bool.false_eq_true, iff_false]
        refine ⟨fun h => hz ((low4 _).mp (by bv_decide)), fun out h => by cases h⟩
  · -- `xyz=`
    subst h3
    have hp2 : lastP2 c2 padChar = 0 := by simp [lastP2, padMask, h2]
    have hm2 : m2Of c2 padChar = qval c2 := by simp [m2Of, h2]
    have hm3 : m3Of padChar = 0 := by simp [m3Of]
    simp only [lastErr, lastP3, hp2, lastM2, padMask, if_true, decodeLast, h2, if_false, clsErr_bad qok_pad,
      hm2, hm3, BitVec.and_allOnes, BitVec.not_allOnes, BitVec.not_zero, BitVec.and_zero, BitVec.or_zero,
      Option.bind_eq_bind]
    cases q0 : qok c0 <;> cases q1 : qok c1 <;> cases q2 : qok c2 <;>
      simp only [clsErr_ok, clsErr_bad, q0, q1, q2, dec6_some, dec6_none, Option.bind_none, Option.bind_some,
        Option.isSome_none, BitVec.zero_or]
    · refine ⟨?_, fun out h => by cases h⟩
      simp only [Bool.false_eq_true, iff_false]; bv_decide
    · refine ⟨?_, fun out h => by cases h⟩
      simp only [Bool.false_eq_true, iff_false]; bv_decide
    · refine ⟨?_, fun out h => by cases h⟩
      simp only [Bool.false_eq_true, iff_false]; bv_decide
    · refine ⟨?_, fun out h => by cases h⟩
      simp only [Bool.false_eq_true, iff_false]; bv_decide
    · refine ⟨?_, fun out h => by cases h⟩
      simp only [Bool.false_eq_true, iff_false]; bv_decide
    · refine ⟨?_, fun out h => by cases h⟩
      simp only [Bool.false_eq_true, iff_false]; bv_decide
    · refine ⟨?_, fun out h => by cases h⟩
      simp only [Bool.false_eq_true, iff_false]; bv_decide
    · by_cases hz : (qval c2).extractLsb' 0 2 = 0
      · have hl := (low2 (qval c2)).mpr hz
        simp only [hz, if_true, pure, Option.isSome_some, iff_true, Option.some.injEq]
        refine ⟨by bv_decide, ?_⟩
        rintro out rfl
        exact ⟨List.take_prefix _ _, by simp [bytesOf] <;> decide⟩
      · simp only [hz, if_false, Option.isSome_none, Bool.false_eq_true, iff_false]
        refine ⟨fun h => hz ((low2 _).mp (by bv_decide)), fun out h => by cases h⟩
  · -- `xy=z`
    subst h2
    have hp2 : lastP2 padChar c3 = 0 := by simp [lastP2, padMask, h3]
    have hp3 : lastP3 c3 = 0 := by simp [lastP3, padMask, h3]
    simp only [lastErr, hp3, hp2, decodeLast, h3, if_false, decodeQuad_eq, qok_pad, Bool.and_false,
      Bool.false_and, clsErr_bad qok_pad, BitVec.not_zero, BitVec.and_allOnes, Option.isSome_none,
      Bool.false_eq_true, iff_false]
    exact ⟨by bv_decide, fun out h => by cases h⟩
  · -- `xyzw`
    have hp2 : lastP2 c2 c3 = 0 := by simp [lastP2, padMask, h3]
    have hp3 : lastP3 c3 = 0 := by simp [lastP3, padMask, h3]
    have hm2 : m2Of c2 c3 = qval c2 := by simp [m2Of, h3]
    have hm3 : m3Of c3 = qval c3 := by simp [m3Of, h3]
    simp only [lastErr, hp3, hp2, decodeLast, h3, if_false, decodeQuad_eq, hm2, hm3, BitVec.not_zero,
      BitVec.and_allOnes, BitVec.and_zero, BitVec.or_zero]
    cases q0 : qok c0 <;> cases q1 : qok c1 <;> cases q2 : qok c2 <;> cases q3 : qok c3 <;>
      simp only [clsErr_ok, clsErr_bad, q0, q1, q2, q3, Bool.and_true, Bool.and_false, Bool.false_and,
        if_true, if_false, Option.isSome_none, Option.isSome_some, Bool.false_eq_true, iff_false, iff_true,
        BitVec.zero_or, BitVec.or_zero]
    · exact ⟨by bv_decide, fun out h => by cases h⟩
    · exact ⟨by bv_decide, fun out h => by cases h⟩
    · exact ⟨by bv_decide, fun out h => by cases h⟩
    · exact ⟨by bv_decide, fun out h => by cases h⟩
    · exact ⟨by bv_decide, fun out h => by cases h⟩
    · exact ⟨by bv_decide, fun out h => by cases h⟩
    · exact ⟨by bv_decide, fun out h => by cases h⟩
    · exact ⟨by bv_decide, fun out h => by cases h⟩
    · exact ⟨by bv_decide, fun out h => by cases h⟩
    · exact ⟨by bv_decide, fun out h => by cases h⟩
    · exact ⟨by bv_decide, fun out h => by cases h⟩
    · exact ⟨by bv_decide, fun out h => by cases h⟩
    · exact ⟨by bv_decide, fun out h => by cases h⟩
    · exact ⟨by bv_decide, fun out h => by cases h⟩
    · exact ⟨by bv_decide, fun out h => by cases h⟩
    · refine ⟨by bv_decide, ?_⟩
      rintro out h
      simp only [Option.some.injEq] at h; subst h
      exact ⟨List.prefix_refl _, by simp⟩

theorem all_take_add (l : List Byte) (j c : Nat) :
    (l.take (j + c)).all qok = ((l.take j).all qok && ((l.drop j).take c).all qok) := by
  rw [take_add_chunk, List.all_append]

end VB64
