import VB64.Arm32.Lemmas

/-! # ARMv7 encode: block lemmas -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

namespace VB64.Arm32

variable [A : Alphabet]
open Instr

/-! ## Lane lemmas -/

def aT (j : Nat) : D := tableReg alphabet j

/-- What `encLook` computes for one lane. -/
def encLookV (b : Byte) : Byte :=
  tbl32 (aT 4) (aT 5) (aT 6) (aT 7) (b - 32) (tbl32 (aT 0) (aT 1) (aT 2) (aT 3) b 0)

theorem encLookV_ok : ∀ b : Byte, b.toNat < 64 → encLookV b = enc6 (b.setWidth 6) := by
  decide_alphabet

theorem enc_lane0 (x y z : Byte) : encLookV (x >>> 2) = (encodeGroup x y z).getD 0 0 := by
  rw [encLookV_ok _ (by have : x >>> 2 < 64 := by bv_decide
                        exact this)]
  simp only [encodeGroup, sextets, group, List.getD_cons_zero]; congr 1; bv_decide

theorem enc_lane1 (x y z : Byte) :
    encLookV (((x <<< 4) ||| (y >>> 4)) &&& 63) = (encodeGroup x y z).getD 1 0 := by
  rw [encLookV_ok _ (by have : ((x <<< 4) ||| (y >>> 4)) &&& 63 < 64 := by bv_decide
                        exact this)]
  simp only [encodeGroup, sextets, group, List.getD_cons_succ, List.getD_cons_zero]; congr 1; bv_decide

theorem enc_lane2 (x y z : Byte) :
    encLookV (((y <<< 2) ||| (z >>> 6)) &&& 63) = (encodeGroup x y z).getD 2 0 := by
  rw [encLookV_ok _ (by have : ((y <<< 2) ||| (z >>> 6)) &&& 63 < 64 := by bv_decide
                        exact this)]
  simp only [encodeGroup, sextets, group, List.getD_cons_succ, List.getD_cons_zero]; congr 1; bv_decide

theorem enc_lane3 (x y z : Byte) : encLookV (z &&& 63) = (encodeGroup x y z).getD 3 0 := by
  rw [encLookV_ok _ (by have : z &&& 63 < 64 := by bv_decide
                        exact this)]
  simp only [encodeGroup, sextets, group, List.getD_cons_succ, List.getD_cons_zero]; congr 1; bv_decide

/-! ## The shared compute block -/

/-- Registers holding constants across the encode loops. -/
structure EncRegs (s : State) : Prop where
  t0 : s.d 16 = aT 0
  t1 : s.d 17 = aT 1
  t2 : s.d 18 = aT 2
  t3 : s.d 19 = aT 3
  t4 : s.d 20 = aT 4
  t5 : s.d 21 = aT 5
  t6 : s.d 22 = aT 6
  t7 : s.d 23 = aT 7
  m63 : s.d 7 = fun _ => 63
  k32 : s.d 28 = fun _ => 32

macro "csimp" : tactic => `(tactic|
  simp [Isa.runBlock, isa, step, State.setD, dAdd, lane, encCompute, encLook])

section
variable (t : State)

/-! Raw block effects, over register contents (no table facts, so `simp`
    never sees the alphabet). -/

theorem encC_d24r : (isa.runBlock encCompute t).d 24 = fun i =>
    tbl32 (t.d 20) (t.d 21) (t.d 22) (t.d 23) ((t.d 0 i >>> 2) - t.d 28 i)
      (tbl32 (t.d 16) (t.d 17) (t.d 18) (t.d 19) (t.d 0 i >>> 2) 0) := by
  funext i; csimp
theorem encC_d25r : (isa.runBlock encCompute t).d 25 = fun i =>
    tbl32 (t.d 20) (t.d 21) (t.d 22) (t.d 23) ((((t.d 0 i <<< 4) ||| (t.d 1 i >>> 4)) &&& t.d 7 i) - t.d 28 i)
      (tbl32 (t.d 16) (t.d 17) (t.d 18) (t.d 19) (((t.d 0 i <<< 4) ||| (t.d 1 i >>> 4)) &&& t.d 7 i) 0) := by
  funext i; csimp
theorem encC_d26r : (isa.runBlock encCompute t).d 26 = fun i =>
    tbl32 (t.d 20) (t.d 21) (t.d 22) (t.d 23) ((((t.d 1 i <<< 2) ||| (t.d 2 i >>> 6)) &&& t.d 7 i) - t.d 28 i)
      (tbl32 (t.d 16) (t.d 17) (t.d 18) (t.d 19) (((t.d 1 i <<< 2) ||| (t.d 2 i >>> 6)) &&& t.d 7 i) 0) := by
  funext i; csimp
theorem encC_d27r : (isa.runBlock encCompute t).d 27 = fun i =>
    tbl32 (t.d 20) (t.d 21) (t.d 22) (t.d 23) ((t.d 2 i &&& t.d 7 i) - t.d 28 i)
      (tbl32 (t.d 16) (t.d 17) (t.d 18) (t.d 19) (t.d 2 i &&& t.d 7 i) 0) := by
  funext i; csimp

variable (hR : EncRegs t)
include hR

macro "cfin" : tactic => `(tactic|
  (rw [hR.t0, hR.t1, hR.t2, hR.t3, hR.t4, hR.t5, hR.t6, hR.t7, hR.k32]; (try rw [hR.m63]); rfl))

theorem encC_d24 : (isa.runBlock encCompute t).d 24 = fun i => encLookV (t.d 0 i >>> 2) := by
  rw [encC_d24r]; cfin
theorem encC_d25 : (isa.runBlock encCompute t).d 25 = fun i =>
    encLookV (((t.d 0 i <<< 4) ||| (t.d 1 i >>> 4)) &&& 63) := by
  rw [encC_d25r]; cfin
theorem encC_d26 : (isa.runBlock encCompute t).d 26 = fun i =>
    encLookV (((t.d 1 i <<< 2) ||| (t.d 2 i >>> 6)) &&& 63) := by
  rw [encC_d26r]; cfin
theorem encC_d27 : (isa.runBlock encCompute t).d 27 = fun i => encLookV (t.d 2 i &&& 63) := by
  rw [encC_d27r]; cfin

/-- Output register `24 + k` holds char `k` of each lane's group. -/
theorem encC_out (i : Fin 8) :
    (isa.runBlock encCompute t).d 24 i = (encodeGroup (t.d 0 i) (t.d 1 i) (t.d 2 i)).getD 0 0 ∧
    (isa.runBlock encCompute t).d 25 i = (encodeGroup (t.d 0 i) (t.d 1 i) (t.d 2 i)).getD 1 0 ∧
    (isa.runBlock encCompute t).d 26 i = (encodeGroup (t.d 0 i) (t.d 1 i) (t.d 2 i)).getD 2 0 ∧
    (isa.runBlock encCompute t).d 27 i = (encodeGroup (t.d 0 i) (t.d 1 i) (t.d 2 i)).getD 3 0 := by
  rw [encC_d24 t hR, encC_d25 t hR, encC_d26 t hR, encC_d27 t hR]
  exact ⟨enc_lane0 .., enc_lane1 .., enc_lane2 .., enc_lane3 ..⟩

end

def encCWs : List DReg := [3, 4, 5, 6, 24, 25, 26, 27, 29]

theorem encC_d (t : State) (r : DReg) (hr : r ∉ encCWs) : (isa.runBlock encCompute t).d r = t.d r :=
  d_block_set encCWs (by decide) t r hr
theorem encC_r (t : State) : (isa.runBlock encCompute t).r = t.r := rs_block (by decide) t
theorem encC_mem (t : State) : (isa.runBlock encCompute t).mem = t.mem := mem_block (by decide) t

/-! ## Frame facts -/

def keepsEnc (i : Instr) : Bool :=
  !(writesR i).contains 3 &&
  (match writesD i with
   | some (t, k) => (List.range k).all fun j => let r := (dAdd t j).val; !(16 ≤ r && r ≤ 23) && r != 7 && r != 28
   | none => true)

def encFrame (s : State) : (Fin 8 → D) × D × D × BitVec 32 :=
  (fun j => s.d (16 + Fin.ofNat 32 j.val), s.d 7, s.d 28, s.r 3)

theorem keepsEnc_sound : ∀ i, keepsEnc i = true → ∀ s, encFrame (step i s) = encFrame s := by
  intro i hi s
  simp only [keepsEnc, Bool.and_eq_true, Bool.not_eq_true'] at hi
  have hv : ∀ r : DReg, (16 ≤ r.val ∧ r.val ≤ 23) ∨ r = 7 ∨ r = 28 → (step i s).d r = s.d r := by
    intro r hr; apply step_d_frame; intro t k hw j hj heq
    rw [hw] at hi; simp only [List.all_eq_true, List.mem_range] at hi
    have := hi.2 j hj; rw [heq] at this
    rcases hr with hr | rfl | rfl
    · simp at this; omega
    · revert this; decide
    · revert this; decide
  simp only [encFrame, Prod.mk.injEq]
  refine ⟨?_, hv 7 (by simp), hv 28 (by simp), ?_⟩
  · funext j; apply hv; left; simp [Fin.val_add]; omega
  · apply step_r_frame; intro h; simp [h] at hi

theorem encRegs_of_frame {s s' : State} (h : encFrame s' = encFrame s) (hR : EncRegs s) : EncRegs s' := by
  simp only [encFrame, Prod.mk.injEq] at h
  obtain ⟨hv, h7, h28, -⟩ := h
  have v := fun j => congrFun hv j
  exact {
    t0 := by have : s'.d 16 = s.d 16 := v 0; rw [this, hR.t0]
    t1 := by have : s'.d 17 = s.d 17 := v 1; rw [this, hR.t1]
    t2 := by have : s'.d 18 = s.d 18 := v 2; rw [this, hR.t2]
    t3 := by have : s'.d 19 = s.d 19 := v 3; rw [this, hR.t3]
    t4 := by have : s'.d 20 = s.d 20 := v 4; rw [this, hR.t4]
    t5 := by have : s'.d 21 = s.d 21 := v 5; rw [this, hR.t5]
    t6 := by have : s'.d 22 = s.d 22 := v 6; rw [this, hR.t6]
    t7 := by have : s'.d 23 = s.d 23 := v 7; rw [this, hR.t7]
    m63 := by rw [h7, hR.m63]
    k32 := by rw [h28, hR.k32] }

theorem frame_block {is : List Instr} (h : is.all keepsEnc = true) (s : State) :
    encFrame (isa.runBlock is s) = encFrame s :=
  isa.runBlock_preserves encFrame keepsEnc keepsEnc_sound is h s

theorem encFrame_r3 {s s' : State} (h : encFrame s' = encFrame s) : s'.r 3 = s.r 3 := by
  simp only [encFrame, Prod.mk.injEq] at h; exact h.2.2.2

/-! ## Block summaries -/

/-- What every encode loop block does, in terms of a chunk of `c` input bytes. -/
structure EncStep (c : Nat) (s s' : State) : Prop where
  mem : s'.mem = s.mem.write (s.r 0) (VB64.encode (s.mem.read (s.r 1) c))
  r0 : s'.r 0 = s.r 0 + BitVec.ofNat 32 ((c + 2) / 3 * 4)
  r1 : s'.r 1 = s.r 1 + BitVec.ofNat 32 c
  r2 : s'.r 2 = s.r 2 - BitVec.ofNat 32 c
  frame : encFrame s' = encFrame s

macro "lsimp" : tactic => `(tactic|
  simp [Isa.runBlock, isa, step, ldN, ldL, stN, stL, State.setR, State.setD, State.setDs, dAdd,
    List.ofFn_succ, at32])

theorem encNeonBody_split : encNeonBody = [vld 3 0 1] ++ encCompute ++ [vst 4 24 0, subi 2 2 24] := rfl

theorem neon_step (s : State) (hR : EncRegs s) : EncStep 24 s (isa.runBlock encNeonBody s) := by
  rw [encNeonBody_split, Isa.runBlock_append, Isa.runBlock_append]
  generalize hs1 : isa.runBlock [vld 3 0 1] s = s1
  have f1 : encFrame s1 = encFrame s := by rw [← hs1]; exact frame_block (by decide) s
  have m1 : s1.mem = s.mem := by rw [← hs1]; exact mem_block (by decide) s
  have r0 : s1.r 0 = s.r 0 := by rw [← hs1]; exact r_block 0 (by decide) s
  have r1 : s1.r 1 = s.r 1 + 24 := by rw [← hs1]; lsimp
  have r2 : s1.r 2 = s.r 2 := by rw [← hs1]; exact r_block 2 (by decide) s
  have d0 : ∀ i : Fin 8, s1.d 0 i = s.mem (s.r 1 + BitVec.ofNat 32 (3 * i.val)) := by
    intro i; rw [← hs1]; lsimp
  have d1 : ∀ i : Fin 8, s1.d 1 i = s.mem (s.r 1 + BitVec.ofNat 32 (3 * i.val + 1)) := by
    intro i; rw [← hs1]; lsimp
  have d2 : ∀ i : Fin 8, s1.d 2 i = s.mem (s.r 1 + BitVec.ofNat 32 (3 * i.val + 2)) := by
    intro i; rw [← hs1]; lsimp
  have hR1 := encRegs_of_frame f1 hR
  have hout := encC_out s1 hR1
  have f2 := frame_block (is := encCompute) (by decide) s1
  have m2 := encC_mem s1; have rr2 := encC_r s1
  generalize isa.runBlock encCompute s1 = s2 at hout f2 m2 rr2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [Isa.runBlock, isa, step, stN, State.setR, setR_mem]
    rw [m2, m1, rr2, r0]
    congr 1
    apply eq_encode_of _ _ 8 (by simp) (by simp)
    intro i hi j hj hp
    simp only [List.getElem_ofFn]
    have e1 : (4 * i + j) % 4 = j := by omega
    have e2 : (4 * i + j) / 4 % 8 = i := by omega
    simp only [e1, e2, grp, Mem32.read_getD _ _ 24 _ (by omega : 3 * i < 24),
      Mem32.read_getD _ _ 24 _ (by omega : 3 * i + 1 < 24), Mem32.read_getD _ _ 24 _ (by omega : 3 * i + 2 < 24)]
    obtain ⟨o0, o1, o2, o3⟩ := hout ⟨i, hi⟩
    rw [d0, d1, d2] at o0 o1 o2 o3
    obtain _ | _ | _ | _ | j := j
    · exact o0
    · exact o1
    · exact o2
    · exact o3
    · omega
  · simp [Isa.runBlock, isa, step, stN, State.setR, rr2, r0, at32]
  · simp [Isa.runBlock, isa, step, stN, State.setR, rr2, r1]
  · simp [Isa.runBlock, isa, step, stN, State.setR, rr2, r2]
  · rw [frame_block (is := [vst 4 24 0, subi 2 2 24]) (by decide) s2, f2, f1]

theorem padChar_eq : padChar = 61 := by decide

theorem encodeGroup_eq (x y z : Byte) : encodeGroup x y z =
    [(encodeGroup x y z).getD 0 0, (encodeGroup x y z).getD 1 0, (encodeGroup x y z).getD 2 0,
      (encodeGroup x y z).getD 3 0] := rfl

theorem encLaneBody_split : encLaneBody = [vldl 3 0 1] ++ encCompute ++ [vstl 4 24 0, subi 2 2 3] := rfl

theorem Mem32.read3 (m : Mem32) (a : BitVec 32) : m.read a 3 = [m a, m (a + 1), m (a + 2)] := by
  simp [Mem32.read, List.ofFn_succ]

theorem lane_step (s : State) (hR : EncRegs s) : EncStep 3 s (isa.runBlock encLaneBody s) := by
  rw [encLaneBody_split, Isa.runBlock_append, Isa.runBlock_append]
  generalize hs1 : isa.runBlock [vldl 3 0 1] s = s1
  have f1 : encFrame s1 = encFrame s := by rw [← hs1]; exact frame_block (by decide) s
  have m1 : s1.mem = s.mem := by rw [← hs1]; exact mem_block (by decide) s
  have r0 : s1.r 0 = s.r 0 := by rw [← hs1]; exact r_block 0 (by decide) s
  have r1 : s1.r 1 = s.r 1 + 3 := by rw [← hs1]; lsimp
  have r2 : s1.r 2 = s.r 2 := by rw [← hs1]; exact r_block 2 (by decide) s
  have d0 : s1.d 0 0 = s.mem (s.r 1) := by rw [← hs1]; lsimp
  have d1 : s1.d 1 0 = s.mem (s.r 1 + 1) := by rw [← hs1]; lsimp
  have d2 : s1.d 2 0 = s.mem (s.r 1 + 2) := by rw [← hs1]; lsimp
  have hR1 := encRegs_of_frame f1 hR
  have hout := encC_out s1 hR1 0
  have f2 := frame_block (is := encCompute) (by decide) s1
  have m2 := encC_mem s1; have rr2 := encC_r s1
  generalize isa.runBlock encCompute s1 = s2 at hout f2 m2 rr2
  rw [d0, d1, d2] at hout
  obtain ⟨o0, o1, o2, o3⟩ := hout
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [Isa.runBlock, isa, step, stL, State.setR, setR_mem, List.ofFn_succ, List.ofFn_zero]
    rw [m2, m1, rr2, r0, Mem32.read3, VB64.encode, VB64.encode, List.append_nil, encodeGroup_eq]
    simp only [dAdd, Fin.ofNat, Nat.zero_mod]
    rw [← o0, ← o1, ← o2, ← o3]; rfl
  · simp [Isa.runBlock, isa, step, stL, State.setR, rr2, r0, at32]
  · simp [Isa.runBlock, isa, step, stL, State.setR, rr2, r1]
  · simp [Isa.runBlock, isa, step, stL, State.setR, rr2, r2]
  · rw [frame_block (is := [vstl 4 24 0, subi 2 2 3]) (by decide) s2, f2, f1]

/-- The tails write one final group and leave r2 alone. -/
structure TailStep (pad : Bool) (c : Nat) (s s' : State) : Prop where
  mem : s'.mem = s.mem.write (s.r 0) (enc pad (s.mem.read (s.r 1) c))
  r0 : s'.r 0 = s.r 0 + BitVec.ofNat 32 (encCap pad c)
  frame : encFrame s' = encFrame s

theorem encTail1_split : encTail1 = [vmovi 1 0, vmovi 2 0, vldl 1 0 1] ++ encCompute ++
    [vmovi 26 61, vmovi 27 61, vstl 4 24 0] := rfl
theorem encTail2_split : encTail2 = [vmovi 2 0, vldl 2 0 1] ++ encCompute ++ [vmovi 27 61, vstl 4 24 0] := rfl

theorem stL4_list (t : State) :
    List.ofFn (n := 4) (fun j => t.d (dAdd 24 j.val) 0) = [t.d 24 0, t.d 25 0, t.d 26 0, t.d 27 0] := by
  simp only [List.ofFn_succ, List.ofFn_zero]; rfl

theorem Mem32.read1 (m : Mem32) (a : BitVec 32) : m.read a 1 = [m a] := by simp [Mem32.read]
theorem Mem32.read2 (m : Mem32) (a : BitVec 32) : m.read a 2 = [m a, m (a + 1)] := by
  simp [Mem32.read, List.ofFn_succ]

theorem stL4_mem (t : State) : (isa.runBlock [vstl 4 24 0] t).mem =
    t.mem.write (t.r 0) [t.d 24 0, t.d 25 0, t.d 26 0, t.d 27 0] := by
  simp only [Isa.runBlock, isa, step, stL, setR_mem]; rw [stL4_list]
theorem stL4_r0 (t : State) : (isa.runBlock [vstl 4 24 0] t).r 0 = t.r 0 + 4 := by
  simp [Isa.runBlock, isa, step, stL, State.setR, at32]

theorem tail1_step (s : State) (hR : EncRegs s) : TailStep true 1 s (isa.runBlock encTail1 s) := by
  rw [encTail1_split, Isa.runBlock_append, Isa.runBlock_append]
  generalize hs1 : isa.runBlock [vmovi 1 0, vmovi 2 0, vldl 1 0 1] s = s1
  have f1 : encFrame s1 = encFrame s := by rw [← hs1]; exact frame_block (by decide) s
  have m1 : s1.mem = s.mem := by rw [← hs1]; exact mem_block (by decide) s
  have r0 : s1.r 0 = s.r 0 := by rw [← hs1]; exact r_block 0 (by decide) s
  have d0 : s1.d 0 0 = s.mem (s.r 1) := by rw [← hs1]; lsimp
  have d1 : s1.d 1 0 = 0 := by rw [← hs1]; lsimp
  have d2 : s1.d 2 0 = 0 := by rw [← hs1]; lsimp
  have hR1 := encRegs_of_frame f1 hR
  have hout := encC_out s1 hR1 0
  have f2 := frame_block (is := encCompute) (by decide) s1
  have m2 := encC_mem s1; have rr2 := encC_r s1
  generalize isa.runBlock encCompute s1 = s2 at hout f2 m2 rr2
  rw [d0, d1, d2] at hout
  obtain ⟨o0, o1, -, -⟩ := hout
  rw [show [vmovi 26 61, vmovi 27 61, vstl 4 24 0] = [vmovi 26 61, vmovi 27 61] ++ [vstl 4 24 0] from rfl,
    Isa.runBlock_append]
  generalize hs3 : isa.runBlock [vmovi 26 61, vmovi 27 61] s2 = s3
  have e24 : s3.d 24 = s2.d 24 := by rw [← hs3]; lsimp
  have e25 : s3.d 25 = s2.d 25 := by rw [← hs3]; lsimp
  have e26 : s3.d 26 = fun _ => 61 := by rw [← hs3]; lsimp
  have e27 : s3.d 27 = fun _ => 61 := by rw [← hs3]; lsimp
  have m3 : s3.mem = s2.mem := by rw [← hs3]; exact mem_block (by decide) s2
  have r3 : s3.r = s2.r := by rw [← hs3]; exact rs_block (by decide) s2
  have f3 : encFrame s3 = encFrame s2 := by rw [← hs3]; exact frame_block (by decide) s2
  refine ⟨?_, ?_, ?_⟩
  · rw [stL4_mem, e24, e25, e26, e27, m3, m2, m1, r3, rr2, r0, o0, o1, Mem32.read1]
    simp only [enc, ite_true, VB64.encode, padChar_eq]
    rw [encodeGroup_eq (s.mem (s.r 1)) 0 0]; rfl
  · rw [stL4_r0, r3, rr2, r0]; rfl
  · rw [frame_block (is := [vstl 4 24 0]) (by decide) s3, f3, f2, f1]

theorem tail2_step (s : State) (hR : EncRegs s) : TailStep true 2 s (isa.runBlock encTail2 s) := by
  rw [encTail2_split, Isa.runBlock_append, Isa.runBlock_append]
  generalize hs1 : isa.runBlock [vmovi 2 0, vldl 2 0 1] s = s1
  have f1 : encFrame s1 = encFrame s := by rw [← hs1]; exact frame_block (by decide) s
  have m1 : s1.mem = s.mem := by rw [← hs1]; exact mem_block (by decide) s
  have r0 : s1.r 0 = s.r 0 := by rw [← hs1]; exact r_block 0 (by decide) s
  have d0 : s1.d 0 0 = s.mem (s.r 1) := by rw [← hs1]; lsimp
  have d1 : s1.d 1 0 = s.mem (s.r 1 + 1) := by rw [← hs1]; lsimp
  have d2 : s1.d 2 0 = 0 := by rw [← hs1]; lsimp
  have hR1 := encRegs_of_frame f1 hR
  have hout := encC_out s1 hR1 0
  have f2 := frame_block (is := encCompute) (by decide) s1
  have m2 := encC_mem s1; have rr2 := encC_r s1
  generalize isa.runBlock encCompute s1 = s2 at hout f2 m2 rr2
  rw [d0, d1, d2] at hout
  obtain ⟨o0, o1, o2, -⟩ := hout
  rw [show [vmovi 27 61, vstl 4 24 0] = [vmovi 27 61] ++ [vstl 4 24 0] from rfl, Isa.runBlock_append]
  generalize hs3 : isa.runBlock [vmovi 27 61] s2 = s3
  have e24 : s3.d 24 = s2.d 24 := by rw [← hs3]; lsimp
  have e25 : s3.d 25 = s2.d 25 := by rw [← hs3]; lsimp
  have e26 : s3.d 26 = s2.d 26 := by rw [← hs3]; lsimp
  have e27 : s3.d 27 = fun _ => 61 := by rw [← hs3]; lsimp
  have m3 : s3.mem = s2.mem := by rw [← hs3]; exact mem_block (by decide) s2
  have r3 : s3.r = s2.r := by rw [← hs3]; exact rs_block (by decide) s2
  have f3 : encFrame s3 = encFrame s2 := by rw [← hs3]; exact frame_block (by decide) s2
  refine ⟨?_, ?_, ?_⟩
  · rw [stL4_mem, e24, e25, e26, e27, m3, m2, m1, r3, rr2, r0, o0, o1, o2, Mem32.read2]
    simp only [enc, ite_true, VB64.encode, padChar_eq]
    rw [encodeGroup_eq (s.mem (s.r 1)) (s.mem (s.r 1 + 1)) 0]; rfl
  · rw [stL4_r0, r3, rr2, r0]; rfl
  · rw [frame_block (is := [vstl 4 24 0]) (by decide) s3, f3, f2, f1]

/-! ### Without padding -/

theorem encTail1Raw_split : encTail1Raw = [vmovi 1 0, vmovi 2 0, vldl 1 0 1] ++ encCompute ++ [vstl 2 24 0] := rfl
theorem encTail2Raw_split : encTail2Raw = [vmovi 2 0, vldl 2 0 1] ++ encCompute ++ [vstl 3 24 0] := rfl

theorem stL2_mem (t : State) : (isa.runBlock [vstl 2 24 0] t).mem =
    t.mem.write (t.r 0) [t.d 24 0, t.d 25 0] := by
  simp only [Isa.runBlock, isa, step, stL, setR_mem, List.ofFn_succ, List.ofFn_zero]; rfl
theorem stL3_mem (t : State) : (isa.runBlock [vstl 3 24 0] t).mem =
    t.mem.write (t.r 0) [t.d 24 0, t.d 25 0, t.d 26 0] := by
  simp only [Isa.runBlock, isa, step, stL, setR_mem, List.ofFn_succ, List.ofFn_zero]; rfl
theorem stL2_r0 (t : State) : (isa.runBlock [vstl 2 24 0] t).r 0 = t.r 0 + 2 := by
  simp [Isa.runBlock, isa, step, stL, State.setR, at32]
theorem stL3_r0 (t : State) : (isa.runBlock [vstl 3 24 0] t).r 0 = t.r 0 + 3 := by
  simp [Isa.runBlock, isa, step, stL, State.setR, at32]

theorem raw1_step (s : State) (hR : EncRegs s) : TailStep false 1 s (isa.runBlock encTail1Raw s) := by
  rw [encTail1Raw_split, Isa.runBlock_append, Isa.runBlock_append]
  generalize hs1 : isa.runBlock [vmovi 1 0, vmovi 2 0, vldl 1 0 1] s = s1
  have f1 : encFrame s1 = encFrame s := by rw [← hs1]; exact frame_block (by decide) s
  have m1 : s1.mem = s.mem := by rw [← hs1]; exact mem_block (by decide) s
  have r0 : s1.r 0 = s.r 0 := by rw [← hs1]; exact r_block 0 (by decide) s
  have d0 : s1.d 0 0 = s.mem (s.r 1) := by rw [← hs1]; lsimp
  have d1 : s1.d 1 0 = 0 := by rw [← hs1]; lsimp
  have d2 : s1.d 2 0 = 0 := by rw [← hs1]; lsimp
  have hout := encC_out s1 (encRegs_of_frame f1 hR) 0
  have f2 := frame_block (is := encCompute) (by decide) s1
  have m2 := encC_mem s1; have rr2 := encC_r s1
  generalize isa.runBlock encCompute s1 = s2 at hout f2 m2 rr2
  rw [d0, d1, d2] at hout
  obtain ⟨o0, o1, -, -⟩ := hout
  refine ⟨?_, ?_, ?_⟩
  · rw [stL2_mem, m2, m1, rr2, r0, o0, o1, Mem32.read1]
    simp only [enc, Bool.false_eq_true, ite_false, VB64.encodeRaw]
    rw [encodeGroup_eq (s.mem (s.r 1)) 0 0]; rfl
  · rw [stL2_r0, rr2, r0]; rfl
  · rw [frame_block (is := [vstl 2 24 0]) (by decide) s2, f2, f1]

theorem raw2_step (s : State) (hR : EncRegs s) : TailStep false 2 s (isa.runBlock encTail2Raw s) := by
  rw [encTail2Raw_split, Isa.runBlock_append, Isa.runBlock_append]
  generalize hs1 : isa.runBlock [vmovi 2 0, vldl 2 0 1] s = s1
  have f1 : encFrame s1 = encFrame s := by rw [← hs1]; exact frame_block (by decide) s
  have m1 : s1.mem = s.mem := by rw [← hs1]; exact mem_block (by decide) s
  have r0 : s1.r 0 = s.r 0 := by rw [← hs1]; exact r_block 0 (by decide) s
  have d0 : s1.d 0 0 = s.mem (s.r 1) := by rw [← hs1]; lsimp
  have d1 : s1.d 1 0 = s.mem (s.r 1 + 1) := by rw [← hs1]; lsimp
  have d2 : s1.d 2 0 = 0 := by rw [← hs1]; lsimp
  have hout := encC_out s1 (encRegs_of_frame f1 hR) 0
  have f2 := frame_block (is := encCompute) (by decide) s1
  have m2 := encC_mem s1; have rr2 := encC_r s1
  generalize isa.runBlock encCompute s1 = s2 at hout f2 m2 rr2
  rw [d0, d1, d2] at hout
  obtain ⟨o0, o1, o2, -⟩ := hout
  refine ⟨?_, ?_, ?_⟩
  · rw [stL3_mem, m2, m1, rr2, r0, o0, o1, o2, Mem32.read2]
    simp only [enc, Bool.false_eq_true, ite_false, VB64.encodeRaw]
    rw [encodeGroup_eq (s.mem (s.r 1)) (s.mem (s.r 1 + 1)) 0]; rfl
  · rw [stL3_r0, rr2, r0]; rfl
  · rw [frame_block (is := [vstl 3 24 0]) (by decide) s2, f2, f1]

theorem tail_step (pad : Bool) (r : Nat) (hr : r = 1 ∨ r = 2) (s : State) (hR : EncRegs s) :
    TailStep pad r s (isa.runBlock (encTail pad r) s) := by
  rcases hr with rfl | rfl <;> cases pad
  · exact raw1_step s hR
  · exact tail1_step s hR
  · exact raw2_step s hR
  · exact tail2_step s hR

end VB64.Arm32
