import VB64.Arm32.DecodeProof

/-! # ARMv7 decode: the final quad -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

set_option linter.unusedSectionVars false

namespace VB64.Arm32

variable [A : Alphabet]
open Instr

/-! ## The final quad against `decodeLast` -/

def lp3 (c3 : Byte) : Byte := mask (c3 == 61)
def lp2 (c2 c3 : Byte) : Byte := mask (c2 == 61) &&& lp3 c3
def lv2' (c2 c3 : Byte) : Byte := laneVal c2 &&& ~~~(lp2 c2 c3)
def lv3' (c3 : Byte) : Byte := laneVal c3 &&& ~~~(lp3 c3)

def lastErrB (c0 c1 c2 c3 : Byte) : Byte :=
  laneVal c0 ||| laneVal c1 ||| lv2' c2 c3 ||| lv3' c3 |||
    (mask ((laneVal c1 &&& 15) != 0) &&& lp2 c2 c3) ||| (mask ((lv2' c2 c3 &&& 3) != 0) &&& lp3 c3)

def lastOut (c0 c1 c2 c3 : Byte) : List Byte :=
  [ (laneVal c0 <<< 2) ||| (laneVal c1 >>> 4),
    (laneVal c1 <<< 4) ||| (lv2' c2 c3 >>> 2),
    (lv2' c2 c3 <<< 6) ||| lv3' c3 ]

theorem laneVal_pad : laneVal 61 = 255 := by decide_alphabet
theorem qok_61 : qok 61 = false := by decide_alphabet

theorem lv_of (c : Byte) : laneVal c = if qok c then (qval c).setWidth 8 else 255 := by
  cases h : qok c
  · simp [laneVal_bad c h]
  · simp [laneVal_ok c h]

theorem lastErrB_A : lastErrB 65 65 65 65 = 0 := by decide_alphabet

theorem mask_t : mask true = 255 := rfl
theorem mask_f : mask false = 0 := rfl

macro "lpre" : tactic => `(tactic| (
  intro out h; cases h
  simp only [bytesOf, quadBytes, List.take, List.cons_prefix_cons, List.prefix_refl, List.nil_prefix,
    and_true, List.length_cons, List.length_nil]
  refine ⟨?_, by decide⟩
  (try simp only [mask]); bv_decide))

macro "lfin" : tactic => `(tactic| (
  try simp only [mask_t, mask_f, beq_self_eq_true, ite_true, ite_false, Bool.false_eq_true, Option.isSome_none,
    pure, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and]
  first
  | exact ⟨by simp only [iff_false]; (try simp only [mask]); bv_decide, fun out h => by cases h⟩
  | (refine ⟨by simp only [Option.isSome_some, iff_true]; (try simp only [mask]); bv_decide, ?_⟩; lpre)
  | (split <;> rename_i hz <;>
       (try simp only [hz, eq_self_iff_true, ite_true, ite_false, if_true, if_false, Option.isSome_none,
         Option.isSome_some, Option.some.injEq])
     · refine ⟨by simp only [Option.isSome_some, iff_true]; (try simp only [mask]); bv_decide, ?_⟩
       lpre
     · exact ⟨by simp only [Option.isSome_none, Bool.false_eq_true, iff_false]; (try simp only [mask]); bv_decide,
         fun out h => by cases h⟩)))

theorem last_spec (c0 c1 c2 c3 : Byte) :
    ((lastErrB c0 c1 c2 c3).msb = false ↔ (decodeLast c0 c1 c2 c3).isSome) ∧
    ∀ out, decodeLast c0 c1 c2 c3 = some out →
      out <+: lastOut c0 c1 c2 c3 ∧
      BitVec.ofNat 32 out.length = 3 + (lp3 c3).signExtend 32 + (lp2 c2 c3).signExtend 32 := by
  by_cases h3 : c3 = 61 <;> by_cases h2 : c2 = 61
  · subst h3 h2
    simp only [lastErrB, lastOut, lv2', lv3', lp2, lp3, decodeLast, padChar_eq, if_true, laneVal_pad,
      Option.bind_eq_bind, lv_of c0, lv_of c1]
    cases q0 : qok c0 <;> cases q1 : qok c1 <;>
      simp only [VB64.dec6_some, VB64.dec6_none, q0, q1, Option.bind_none, Option.bind_some,
        Option.isSome_none, if_true, if_false] <;> lfin
  · subst h3
    have e2 : (c2 == 61) = false := by simpa using h2
    simp only [lastErrB, lastOut, lv2', lv3', lp2, lp3, decodeLast, padChar_eq, if_true, h2, if_false,
      laneVal_pad, Option.bind_eq_bind, lv_of c0, lv_of c1, lv_of c2, e2]
    cases q0 : qok c0 <;> cases q1 : qok c1 <;> cases q2 : qok c2 <;>
      simp only [VB64.dec6_some, VB64.dec6_none, q0, q1, q2, Option.bind_none, Option.bind_some,
        Option.isSome_none, if_true, if_false] <;> lfin
  · subst h2
    have e3 : (c3 == 61) = false := by simpa using h3
    simp only [lastErrB, lastOut, lv2', lv3', lp2, lp3, decodeLast, padChar_eq, h3, if_false, decodeQuad_eq,
      qok_61, laneVal_pad, lv_of c0, lv_of c1, lv_of c3, e3]
    cases q0 : qok c0 <;> cases q1 : qok c1 <;> cases q3 : qok c3 <;> (try simp only [q0, q1, q3]) <;> lfin
  · have e3 : (c3 == 61) = false := by simpa using h3
    have e2 : (c2 == 61) = false := by simpa using h2
    simp only [lastErrB, lastOut, lv2', lv3', lp2, lp3, decodeLast, padChar_eq, h3, if_false, decodeQuad_eq,
      lv_of c0, lv_of c1, lv_of c2, lv_of c3, e3, e2]
    cases q0 : qok c0 <;> cases q1 : qok c1 <;> cases q2 : qok c2 <;> cases q3 : qok c3 <;>
      (try simp only [q0, q1, q2, q3]) <;> lfin

/-! ## The block -/

def lastLook : List Instr := decLook 0 4 ++ decLook 1 5 ++ decLook 2 6 ++ decLook 3 7
def padL : List Instr :=
  [ vmovi 28 61, vceq 16 3 28, vceq 17 2 28, vand 17 17 16,
    vbic 7 7 16, vbic 6 6 17,
    vorr 30 30 4, vorr 30 30 5, vorr 30 30 6, vorr 30 30 7,
    vmovi 28 15, vtst 31 5 28, vand 31 31 17, vorr 30 30 31,
    vmovi 28 3, vtst 31 6 28, vand 31 31 16, vorr 30 30 31 ]

theorem decLast_eq : decLast = [vldl 4 0 1] ++ lastLook ++ padL ++ decPack ++ [vstl 3 4 0] := rfl

macro "psimp" : tactic => `(tactic|
  simp [Isa.runBlock, isa, step, State.setD, lane, dAdd, decLook, lookRaw, lastLook, padL, lp2, lp3])

section
variable (t : State)
theorem ll_d4 : (isa.runBlock lastLook t).d 4 = fun i => lookRaw t (t.d 0 i) i := by funext i; psimp
theorem ll_d5 : (isa.runBlock lastLook t).d 5 = fun i => lookRaw t (t.d 1 i) i := by funext i; psimp
theorem ll_d6 : (isa.runBlock lastLook t).d 6 = fun i => lookRaw t (t.d 2 i) i := by funext i; psimp
theorem ll_d7 : (isa.runBlock lastLook t).d 7 = fun i => lookRaw t (t.d 3 i) i := by funext i; psimp

theorem pl_d16 : (isa.runBlock padL t).d 16 = fun i => lp3 (t.d 3 i) := by funext i; psimp
theorem pl_d17 : (isa.runBlock padL t).d 17 = fun i => lp2 (t.d 2 i) (t.d 3 i) := by funext i; psimp
theorem pl_d6 : (isa.runBlock padL t).d 6 = fun i => t.d 6 i &&& ~~~(lp2 (t.d 2 i) (t.d 3 i)) := by
  funext i; psimp
theorem pl_d7 : (isa.runBlock padL t).d 7 = fun i => t.d 7 i &&& ~~~(lp3 (t.d 3 i)) := by funext i; psimp
theorem pl_d30 : (isa.runBlock padL t).d 30 = fun i =>
    t.d 30 i ||| t.d 4 i ||| t.d 5 i ||| (t.d 6 i &&& ~~~(lp2 (t.d 2 i) (t.d 3 i))) |||
      (t.d 7 i &&& ~~~(lp3 (t.d 3 i))) |||
      (mask ((t.d 5 i &&& 15) != 0) &&& lp2 (t.d 2 i) (t.d 3 i)) |||
      (mask (((t.d 6 i &&& ~~~(lp2 (t.d 2 i) (t.d 3 i))) &&& 3) != 0) &&& lp3 (t.d 3 i)) := by
  funext i; psimp
end

structure LastC (c0 c1 c2 c3 e : Byte) (u : State) (i : Fin 8) : Prop where
  o4 : u.d 4 i = (laneVal c0 <<< 2) ||| (laneVal c1 >>> 4)
  o5 : u.d 5 i = (laneVal c1 <<< 4) ||| (lv2' c2 c3 >>> 2)
  o6 : u.d 6 i = (lv2' c2 c3 <<< 6) ||| lv3' c3
  p3 : u.d 16 i = lp3 c3
  p2 : u.d 17 i = lp2 c2 c3
  err : u.d 30 i = e ||| lastErrB c0 c1 c2 c3

def lastC : List Instr := lastLook ++ padL ++ decPack

theorem lastC_lane (t : State) (hR : DecRegs t) (i : Fin 8) :
    LastC (t.d 0 i) (t.d 1 i) (t.d 2 i) (t.d 3 i) (t.d 30 i) (isa.runBlock lastC t) i := by
  rw [lastC, Isa.runBlock_append, Isa.runBlock_append]
  have a4 := ll_d4 t; have a5 := ll_d5 t; have a6 := ll_d6 t; have a7 := ll_d7 t
  have ad : ∀ r : DReg, r ∉ [4, 5, 6, 7, 31] → (isa.runBlock lastLook t).d r = t.d r := fun r hr =>
    d_block_set [4, 5, 6, 7, 31] (by decide) t r hr
  generalize isa.runBlock lastLook t = s2 at a4 a5 a6 a7 ad
  have b16 := pl_d16 s2; have b17 := pl_d17 s2; have b6 := pl_d6 s2; have b7 := pl_d7 s2
  have b30 := pl_d30 s2
  have bd : ∀ r : DReg, r ∉ [16, 17, 6, 7, 28, 30, 31] → (isa.runBlock padL s2).d r = s2.d r := fun r hr =>
    d_block_set [16, 17, 6, 7, 28, 30, 31] (by decide) s2 r hr
  generalize isa.runBlock padL s2 = s3 at b16 b17 b6 b7 b30 bd
  have p4 := pack_d4 s3; have p5 := pack_d5 s3; have p6 := pack_d6 s3
  have pd : ∀ r : DReg, r ∉ [4, 5, 6, 31] → (isa.runBlock decPack s3).d r = s3.d r := fun r hr =>
    d_block_set [4, 5, 6, 31] (by decide) s3 r hr
  generalize isa.runBlock decPack s3 = s4 at p4 p5 p6 pd
  have c0 : s2.d 0 = t.d 0 := ad 0 (by decide)
  have c1 : s2.d 1 = t.d 1 := ad 1 (by decide)
  have c2 : s2.d 2 = t.d 2 := ad 2 (by decide)
  have c3 : s2.d 3 = t.d 3 := ad 3 (by decide)
  have e30 : s2.d 30 = t.d 30 := ad 30 (by decide)
  have v0 : s2.d 4 i = laneVal (t.d 0 i) := by rw [a4]; exact lookRaw_eq t hR _ _
  have v1 : s2.d 5 i = laneVal (t.d 1 i) := by rw [a5]; exact lookRaw_eq t hR _ _
  have v2 : s2.d 6 i = laneVal (t.d 2 i) := by rw [a6]; exact lookRaw_eq t hR _ _
  have v3 : s2.d 7 i = laneVal (t.d 3 i) := by rw [a7]; exact lookRaw_eq t hR _ _
  have w4 : s3.d 4 i = laneVal (t.d 0 i) := by rw [bd 4 (by decide), v0]
  have w5 : s3.d 5 i = laneVal (t.d 1 i) := by rw [bd 5 (by decide), v1]
  have w6 : s3.d 6 i = lv2' (t.d 2 i) (t.d 3 i) := by rw [b6]; simp only [v2, c2, c3, lv2']
  have w7 : s3.d 7 i = lv3' (t.d 3 i) := by rw [b7]; simp only [v3, c3, lv3']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [p4]; simp only [w4, w5]
  · rw [p5]; simp only [w5, w6]
  · rw [p6]; simp only [w6, w7]
  · rw [pd 16 (by decide), b16]; simp only [c3]
  · rw [pd 17 (by decide), b17]; simp only [c2, c3]
  · rw [pd 30 (by decide), b30]
    simp only [v0, v1, v2, v3, c2, c3, e30, lastErrB, lv2', lv3', BitVec.or_assoc]

structure LastStep (s s' : State) : Prop where
  mem : s'.mem = s.mem.write (s.r 0) (lastOut (mc s 0) (mc s 1) (mc s 2) (mc s 3))
  r0 : s'.r 0 = s.r 0 + 3
  r3 : s'.r 3 = s.r 3
  p3 : s'.d 16 0 = lp3 (mc s 3)
  p2 : s'.d 17 0 = lp2 (mc s 2) (mc s 3)
  err0 : s'.d 30 0 = s.d 30 0 ||| lastErrB (mc s 0) (mc s 1) (mc s 2) (mc s 3)
  errN : ∀ i : Fin 8, i.val ≠ 0 → s'.d 30 i = s.d 30 i

theorem stL3_list' (t : State) :
    List.ofFn (n := 3) (fun j => t.d (dAdd 4 j.val) 0) = [t.d 4 0, t.d 5 0, t.d 6 0] := by
  simp only [List.ofFn_succ, List.ofFn_zero]; rfl

theorem last_dstep (s : State) (hR : DecRegs s) (hA : LanesA s) : LastStep s (isa.runBlock decLast s) := by
  rw [decLast_eq, show [vldl 4 0 1] ++ lastLook ++ padL ++ decPack ++ [vstl 3 4 0] =
    [vldl 4 0 1] ++ lastC ++ [vstl 3 4 0] by simp [lastC], Isa.runBlock_append, Isa.runBlock_append]
  generalize hs1 : isa.runBlock [vldl 4 0 1] s = s1
  have m1 : s1.mem = s.mem := by rw [← hs1]; exact mem_block (by decide) s
  have r0 : s1.r 0 = s.r 0 := by rw [← hs1]; exact r_block 0 (by decide) s
  have r3 : s1.r 3 = s.r 3 := by rw [← hs1]; exact r_block 3 (by decide) s
  have hi1 : ∀ r : DReg, 4 ≤ r.val → s1.d r = s.d r := fun r h => by
    rw [← hs1]; apply d_block_set [0, 1, 2, 3] (by decide) s r
    intro hm; simp at hm; rcases hm with rfl | rfl | rfl | rfl <;> revert h <;> decide
  have dk0 : s1.d 0 0 = mc s 0 := by rw [← hs1]; lsimp; simp [mc]
  have dk1 : s1.d 1 0 = mc s 1 := by rw [← hs1]; lsimp
  have dk2 : s1.d 2 0 = mc s 2 := by rw [← hs1]; lsimp
  have dk3 : s1.d 3 0 = mc s 3 := by rw [← hs1]; lsimp
  have dkN : ∀ i : Fin 8, i.val ≠ 0 → s1.d 0 i = s.d 0 i ∧ s1.d 1 i = s.d 1 i ∧ s1.d 2 i = s.d 2 i ∧
      s1.d 3 i = s.d 3 i := by
    intro i hi; rw [← hs1]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> lsimp <;> intro h <;> exact absurd (congrArg Fin.val h) hi
  have d30 : s1.d 30 = s.d 30 := hi1 30 (by decide)
  have hR1 : DecRegs s1 := decRegs_of (fun r h _ => hi1 r (by omega)) hR
  have hl := lastC_lane s1 hR1
  have hr : (isa.runBlock lastC s1).r = s1.r := rs_block (by decide) s1
  have hm : (isa.runBlock lastC s1).mem = s1.mem := mem_block (by decide) s1
  generalize isa.runBlock lastC s1 = s2 at hl hr hm
  have post_d : ∀ r, (isa.runBlock [vstl 3 4 0] s2).d r = s2.d r := fun r =>
    d_block_set [] (by decide) s2 r (by simp)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Isa.runBlock, isa, step, stL, State.setR, setR_mem]
    rw [stL3_list', hm, m1, hr, r0, (hl 0).o4, (hl 0).o5, (hl 0).o6, dk0, dk1, dk2, dk3]; rfl
  · simp [Isa.runBlock, isa, step, stL, State.setR, hr, r0, at32]
  · rw [r_block 3 (is := [vstl 3 4 0]) (by decide) s2, hr, r3]
  · rw [post_d, (hl 0).p3, dk3]
  · rw [post_d, (hl 0).p2, dk2, dk3]
  · rw [post_d, (hl 0).err, d30, dk0, dk1, dk2, dk3]
  · intro i hi
    obtain ⟨e0, e1, e2, e3⟩ := dkN i hi
    obtain ⟨a0, a1, a2, a3⟩ := hA i hi
    rw [post_d, (hl i).err, d30, e0, e1, e2, e3, a0, a1, a2, a3, lastErrB_A]
    simp

end VB64.Arm32
