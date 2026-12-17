import VB64.Arm.Safety
import VB64.MemLemmas
import VB64.SpecBlocks
import Std.Tactic.BVDecide

/-! # AArch64 encode: functional correctness -/

namespace VB64.Arm
open Instr

/-! ## Lane lemmas -/

def alphaT (j : Nat) : V := tableReg alphabet j

theorem tbl_alpha : ∀ b : Byte, b.toNat < 64 →
    tblLookup (alphaT 0) (alphaT 1) (alphaT 2) (alphaT 3) b 0 = enc6 (b.setWidth 6) := by
  decide

theorem enc_lane0 (x y z : Byte) :
    tblLookup (alphaT 0) (alphaT 1) (alphaT 2) (alphaT 3) (x >>> 2) 0 = (encodeGroup x y z).getD 0 0 := by
  rw [tbl_alpha _ (by have : x >>> 2 < 64 := by bv_decide
                      exact this)]
  simp only [encodeGroup, sextets, group, List.getD_cons_zero]; congr 1; bv_decide

theorem enc_lane1 (x y z : Byte) :
    tblLookup (alphaT 0) (alphaT 1) (alphaT 2) (alphaT 3) (((x <<< 4) ||| (y >>> 4)) &&& 63) 0 =
      (encodeGroup x y z).getD 1 0 := by
  rw [tbl_alpha _ (by have : ((x <<< 4) ||| (y >>> 4)) &&& 63 < 64 := by bv_decide
                      exact this)]
  simp only [encodeGroup, sextets, group, List.getD_cons_succ, List.getD_cons_zero]; congr 1; bv_decide

theorem enc_lane2 (x y z : Byte) :
    tblLookup (alphaT 0) (alphaT 1) (alphaT 2) (alphaT 3) (((y <<< 2) ||| (z >>> 6)) &&& 63) 0 =
      (encodeGroup x y z).getD 2 0 := by
  rw [tbl_alpha _ (by have : ((y <<< 2) ||| (z >>> 6)) &&& 63 < 64 := by bv_decide
                      exact this)]
  simp only [encodeGroup, sextets, group, List.getD_cons_succ, List.getD_cons_zero]; congr 1; bv_decide

theorem enc_lane3 (x y z : Byte) :
    tblLookup (alphaT 0) (alphaT 1) (alphaT 2) (alphaT 3) (z &&& 63) 0 = (encodeGroup x y z).getD 3 0 := by
  rw [tbl_alpha _ (by have : z &&& 63 < 64 := by bv_decide
                      exact this)]
  simp only [encodeGroup, sextets, group, List.getD_cons_succ, List.getD_cons_zero]; congr 1; bv_decide

/-! ## The NEON block -/

def encNeonPre : List Instr := encNeonBody.take 15

theorem encNeonBody_split : encNeonBody = encNeonPre ++ [st4 24 0, subi 2 2 48] := rfl

/-- Registers holding constants across the encode loops. -/
structure EncRegs (s : State) : Prop where
  t0 : s.v 16 = alphaT 0
  t1 : s.v 17 = alphaT 1
  t2 : s.v 18 = alphaT 2
  t3 : s.v 19 = alphaT 3
  m63 : s.v 31 = fun _ => 63
  k9 : s.x 9 = 25
  k10 : s.x 10 = 51
  k11 : s.x 11 = 61
  k12 : s.x 12 = 62
  k13 : s.x 13 = 6
  k14 : s.x 14 = 75
  k15 : s.x 15 = 15
  k16 : s.x 16 = 3

abbrev inB (s : State) (k : Nat) (i : Fin 16) : Byte := s.mem (s.x 1 + BitVec.ofNat 64 (3 * i.val + k))

section
variable (s : State)

macro "neon_simp" : tactic => `(tactic|
  simp [encNeonPre, encNeonBody, Isa.runBlock, isa, step, ldN, State.setX, State.setV,
    State.setVs, rAdd, List.ofFn_succ, lane, inB])

theorem encPre_v24 : (isa.runBlock encNeonPre s).v 24 = fun i =>
    tblLookup (s.v 16) (s.v 17) (s.v 18) (s.v 19) ((inB s 0 i) >>> 2) 0 := by neon_simp
theorem encPre_v25 (h : s.v 31 = fun _ => 63) : (isa.runBlock encNeonPre s).v 25 = fun i =>
    tblLookup (s.v 16) (s.v 17) (s.v 18) (s.v 19) ((((inB s 0 i) <<< 4) ||| ((inB s 1 i) >>> 4)) &&& 63) 0 := by
  neon_simp; simp [h]
theorem encPre_v26 (h : s.v 31 = fun _ => 63) : (isa.runBlock encNeonPre s).v 26 = fun i =>
    tblLookup (s.v 16) (s.v 17) (s.v 18) (s.v 19) ((((inB s 1 i) <<< 2) ||| ((inB s 2 i) >>> 6)) &&& 63) 0 := by
  neon_simp; simp [h]
theorem encPre_v27 (h : s.v 31 = fun _ => 63) : (isa.runBlock encNeonPre s).v 27 = fun i =>
    tblLookup (s.v 16) (s.v 17) (s.v 18) (s.v 19) ((inB s 2 i) &&& 63) 0 := by
  neon_simp; simp [h]
theorem encPre_mem : (isa.runBlock encNeonPre s).mem = s.mem := by neon_simp
theorem encPre_x : (isa.runBlock encNeonPre s).x = fun r => if r = 1 then s.x 1 + 48 else s.x r := by
  funext r; neon_simp
end

theorem Mem.read_getD (m : Mem) (a : BitVec 64) (n i : Nat) (h : i < n) :
    (m.read a n).getD i 0 = m (a + BitVec.ofNat 64 i) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega)]; simp

theorem encNeon_mem (s : State) (hR : EncRegs s) :
    (isa.runBlock encNeonBody s).mem = s.mem.write (s.x 0) (VB64.encode (s.mem.read (s.x 1) 48)) := by
  rw [encNeonBody_split, Isa.runBlock_append]
  generalize hs1 : isa.runBlock encNeonPre s = s1
  have hm := encPre_mem s; have hx := encPre_x s
  have h24 := encPre_v24 s; have h25 := encPre_v25 s hR.m63
  have h26 := encPre_v26 s hR.m63; have h27 := encPre_v27 s hR.m63
  rw [hs1] at hm hx h24 h25 h26 h27
  simp only [Isa.runBlock, isa, step, stN, State.setX]
  rw [hm, show s1.x 0 = s.x 0 by rw [hx]; simp]
  congr 1
  apply eq_encode_of _ _ 16 (by simp) (by simp)
  intro i hi j hj hp
  simp only [List.getElem_ofFn]
  have e1 : (4 * i + j) % 4 = j := by omega
  have e2 : (4 * i + j) / 4 % 16 = i := by omega
  simp only [e1, e2, grp, Mem.read_getD _ _ 48 _ (by omega : 3 * i < 48),
    Mem.read_getD _ _ 48 _ (by omega : 3 * i + 1 < 48), Mem.read_getD _ _ 48 _ (by omega : 3 * i + 2 < 48)]
  rw [hR.t0, hR.t1, hR.t2, hR.t3] at h24 h25 h26 h27
  obtain _ | _ | _ | _ | j := j
  · simp only [rAdd, Fin.ofNat, Nat.zero_mod]; rw [show (24 : Reg) + ⟨0, _⟩ = 24 from rfl, h24]
    exact enc_lane0 _ _ _
  · rw [show rAdd 24 1 = 25 from rfl, h25]; exact enc_lane1 _ _ _
  · rw [show rAdd 24 2 = 26 from rfl, h26]; exact enc_lane2 _ _ _
  · rw [show rAdd 24 3 = 27 from rfl, h27]; exact enc_lane3 _ _ _
  · omega



/-! ## Scalar blocks -/

def encA (v : BitVec 6) : Byte :=
  let w : BitVec 64 := v.setWidth 64
  let c := w + 65
  let c := c + (((25 - w).sshiftRight 63) &&& 6)
  let c := c - (((51 - w).sshiftRight 63) &&& 75)
  let c := c - (((61 - w).sshiftRight 63) &&& 15)
  let c := c + (((62 - w).sshiftRight 63) &&& 3)
  c.setWidth 8

theorem enc6_eq_encA : ∀ v, enc6 v = encA v := by decide

theorem padChar_eq : padChar = 61 := by decide

macro "blk_simp" : tactic => `(tactic|
  simp [Isa.runBlock, isa, step, ldN, stN, State.setX, State.setV, State.setVs, rAdd,
    List.ofFn_succ, lane, encScalarBody, encSextet, encMap, encTail1, encTail2, padPair])

def scalarPre : List Instr := encScalarBody.take (encScalarBody.length - 4)
theorem encScalarBody_split : encScalarBody = scalarPre ++ [strw 8 0 0, addi 0 0 4, addi 1 1 3, subi 2 2 3] := rfl
def tail1Pre : List Instr := encTail1.take (encTail1.length - 2)
theorem encTail1_split : encTail1 = tail1Pre ++ [strw 8 0 0, addi 0 0 4] := rfl
def tail2Pre : List Instr := encTail2.take (encTail2.length - 2)
theorem encTail2_split : encTail2 = tail2Pre ++ [strw 8 0 0, addi 0 0 4] := rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem scalarPre_x8 (s : State) (hR : EncRegs s) :
    leBytes ((isa.runBlock scalarPre s).x 8) 4 =
      encodeGroup (s.mem (s.x 1)) (s.mem (s.x 1 + 1)) (s.mem (s.x 1 + 2)) := by
  simp [scalarPre, encScalarBody, encSextet, encMap, Isa.runBlock, isa, step, State.setX, hR.k9, hR.k10,
    hR.k11, hR.k12, hR.k13, hR.k14, hR.k15, hR.k16]
  simp only [leBytes, encodeGroup, sextets, group, enc6_eq_encA, encA, List.ofFn_succ, List.ofFn_zero]
  generalize s.mem (s.x 1) = a
  generalize s.mem (s.x 1 + 1) = b
  generalize s.mem (s.x 1 + 2) = c
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> bv_decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem tail1Pre_x8 (s : State) (hR : EncRegs s) :
    leBytes ((isa.runBlock tail1Pre s).x 8) 4 = VB64.encode [s.mem (s.x 1)] := by
  simp [tail1Pre, encTail1, encSextet, encMap, padPair, Isa.runBlock, isa, step, State.setX, hR.k9, hR.k10,
    hR.k11, hR.k12, hR.k13, hR.k14, hR.k15, hR.k16]
  simp only [leBytes, VB64.encode, encodeGroup, sextets, group, enc6_eq_encA, encA, List.ofFn_succ,
    List.ofFn_zero, padChar_eq, List.take, List.cons_append, List.nil_append]
  generalize s.mem (s.x 1) = a
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> bv_decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem tail2Pre_x8 (s : State) (hR : EncRegs s) :
    leBytes ((isa.runBlock tail2Pre s).x 8) 4 = VB64.encode [s.mem (s.x 1), s.mem (s.x 1 + 1)] := by
  simp [tail2Pre, encTail2, encSextet, encMap, Isa.runBlock, isa, step, State.setX, hR.k9, hR.k10,
    hR.k11, hR.k12, hR.k13, hR.k14, hR.k15, hR.k16]
  simp only [leBytes, VB64.encode, encodeGroup, sextets, group, enc6_eq_encA, encA, List.ofFn_succ,
    List.ofFn_zero, padChar_eq, List.take, List.cons_append, List.nil_append]
  generalize s.mem (s.x 1) = a
  generalize s.mem (s.x 1 + 1) = b
  simp only [List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> bv_decide

/-! ## Frame facts for blocks, by a decidable check -/

def keepsEnc (i : Instr) : Bool :=
  (match writesX i with | some d => !(9 ≤ d.val && d.val ≤ 16) && d.val != 3 | none => true) &&
  (match writesV i with
   | some (t, k) => (List.range k).all fun j => let r := (rAdd t j).val; !(16 ≤ r && r ≤ 19) && r != 31
   | none => true)

def encFrame (s : State) : (Fin 4 → V) × V × (Fin 8 → BitVec 64) × BitVec 64 :=
  (fun j => s.v (16 + Fin.ofNat 32 j.val), s.v 31, fun k => s.x (9 + Fin.ofNat 32 k.val), s.x 3)

theorem keepsEnc_sound : ∀ i, keepsEnc i = true → ∀ s, encFrame (step i s) = encFrame s := by
  intro i hi s
  simp only [keepsEnc, Bool.and_eq_true] at hi
  have hx : ∀ r : Reg, (9 ≤ r.val ∧ r.val ≤ 16) ∨ r = 3 → (step i s).x r = s.x r := by
    intro r hr; apply step_x_frame; intro hw; rw [hw] at hi; simp at hi
    rcases hr with hr | rfl
    · have := hi.1; omega
    · exact hi.1.2 rfl
  have hv : ∀ r : Reg, (16 ≤ r.val ∧ r.val ≤ 19) ∨ r = 31 → (step i s).v r = s.v r := by
    intro r hr; apply step_v_frame; intro t k hw j hj heq
    rw [hw] at hi; simp only [List.all_eq_true, List.mem_range] at hi
    have := hi.2 j hj; rw [heq] at this
    rcases hr with hr | rfl
    · simp at this; omega
    · revert this; decide
  simp only [encFrame, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · funext j; apply hv; left; simp [Fin.val_add]; omega
  · exact hv 31 (Or.inr rfl)
  · funext k; apply hx; left; simp [Fin.val_add]; omega
  · exact hx 3 (Or.inr rfl)

theorem encRegs_of_frame {s s' : State} (h : encFrame s' = encFrame s) (hR : EncRegs s) : EncRegs s' := by
  simp only [encFrame, Prod.mk.injEq] at h
  obtain ⟨hv, h31, hx, -⟩ := h
  have v := fun j => congrFun hv j
  have x := fun k => congrFun hx k
  exact {
    t0 := by have : s'.v 16 = s.v 16 := v 0; rw [this, hR.t0]
    t1 := by have : s'.v 17 = s.v 17 := v 1; rw [this, hR.t1]
    t2 := by have : s'.v 18 = s.v 18 := v 2; rw [this, hR.t2]
    t3 := by have : s'.v 19 = s.v 19 := v 3; rw [this, hR.t3]
    m63 := by rw [h31, hR.m63]
    k9 := by have : s'.x 9 = s.x 9 := x 0; rw [this, hR.k9]
    k10 := by have : s'.x 10 = s.x 10 := x 1; rw [this, hR.k10]
    k11 := by have : s'.x 11 = s.x 11 := x 2; rw [this, hR.k11]
    k12 := by have : s'.x 12 = s.x 12 := x 3; rw [this, hR.k12]
    k13 := by have : s'.x 13 = s.x 13 := x 4; rw [this, hR.k13]
    k14 := by have : s'.x 14 = s.x 14 := x 5; rw [this, hR.k14]
    k15 := by have : s'.x 15 = s.x 15 := x 6; rw [this, hR.k15]
    k16 := by have : s'.x 16 = s.x 16 := x 7; rw [this, hR.k16] }

theorem frame_block {is : List Instr} (h : is.all keepsEnc = true) (s : State) :
    encFrame (isa.runBlock is s) = encFrame s :=
  isa.runBlock_preserves encFrame keepsEnc keepsEnc_sound is h s

/-! ## Block summaries -/

/-- What every encode block does, in terms of a chunk of `c` input bytes. -/
structure EncStep (c : Nat) (s s' : State) : Prop where
  mem : s'.mem = s.mem.write (s.x 0) (VB64.encode (s.mem.read (s.x 1) c))
  x0 : s'.x 0 = s.x 0 + BitVec.ofNat 64 ((c + 2) / 3 * 4)
  x1 : s'.x 1 = s.x 1 + BitVec.ofNat 64 c
  x2 : s'.x 2 = s.x 2 - BitVec.ofNat 64 c
  frame : encFrame s' = encFrame s

theorem neon_step (s : State) (hR : EncRegs s) : EncStep 48 s (isa.runBlock encNeonBody s) where
  mem := encNeon_mem s hR
  x0 := by simp [encNeonBody, Isa.runBlock, isa, step, ldN, stN, State.setX, State.setV, State.setVs, rAdd,
    List.ofFn_succ, lane]
  x1 := by simp [encNeonBody, Isa.runBlock, isa, step, ldN, stN, State.setX, State.setV, State.setVs, rAdd,
    List.ofFn_succ, lane]
  x2 := by simp [encNeonBody, Isa.runBlock, isa, step, ldN, stN, State.setX, State.setV, State.setVs, rAdd,
    List.ofFn_succ, lane]
  frame := frame_block (by decide) s

theorem Mem.read3 (m : Mem) (a : BitVec 64) : m.read a 3 = [m a, m (a + 1), m (a + 2)] := by
  simp [Mem.read, List.ofFn_succ]

def noStore : Instr → Bool
  | .strb .. | .strh .. | .strw .. | .st3 .. | .st4 .. => false
  | _ => true

@[simp] theorem setVs_mem (s : State) (t : Reg) (vs : List V) : (s.setVs t vs).mem = s.mem := by
  induction vs generalizing s t with
  | nil => rfl
  | cons v vs ih => simp [State.setVs, ih, State.setV]

theorem noStore_sound : ∀ i, noStore i = true → ∀ s, (step i s).mem = s.mem := by
  intro i hi s; cases i <;> simp_all [noStore, step, ldN, State.setX, State.setV]

theorem mem_block {is : List Instr} (h : is.all noStore = true) (s : State) :
    (isa.runBlock is s).mem = s.mem :=
  isa.runBlock_preserves (fun s => s.mem) noStore noStore_sound is h s

def keepsX (r : Reg) (i : Instr) : Bool := writesX i != some r

theorem x_block (r : Reg) {is : List Instr} (h : is.all (keepsX r) = true) (s : State) :
    (isa.runBlock is s).x r = s.x r :=
  isa.runBlock_preserves (fun s => s.x r) (keepsX r)
    (fun i hi s => step_x_frame i s r (by simpa [keepsX] using hi)) is h s

set_option maxRecDepth 100000 in
theorem scalar_step (s : State) (hR : EncRegs s) : EncStep 3 s (isa.runBlock encScalarBody s) := by
  rw [encScalarBody_split, Isa.runBlock_append]
  have h8 := scalarPre_x8 s hR
  have hm := mem_block (is := scalarPre) (by decide) s
  have h0 := x_block 0 (is := scalarPre) (by decide) s
  have h1 := x_block 1 (is := scalarPre) (by decide) s
  have h2 := x_block 2 (is := scalarPre) (by decide) s
  have fr := frame_block (is := scalarPre) (by decide) s
  generalize isa.runBlock scalarPre s = s1 at h8 hm h0 h1 h2 fr
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [Isa.runBlock, isa, step, State.setX]
    rw [hm, h0, h8, Mem.read3]; simp [VB64.encode]
  · simp [Isa.runBlock, isa, step, State.setX, h0]
  · simp [Isa.runBlock, isa, step, State.setX, h1]
  · simp [Isa.runBlock, isa, step, State.setX, h2]
  · rw [frame_block (is := [strw 8 0 0, addi 0 0 4, addi 1 1 3, subi 2 2 3]) (by decide) s1, fr]

/-- The tails write one final quad and leave x1, x2 alone. -/
structure TailStep (c : Nat) (s s' : State) : Prop where
  mem : s'.mem = s.mem.write (s.x 0) (VB64.encode (s.mem.read (s.x 1) c))
  x0 : s'.x 0 = s.x 0 + BitVec.ofNat 64 ((c + 2) / 3 * 4)
  frame : encFrame s' = encFrame s

set_option maxRecDepth 100000 in
theorem tail1_step (s : State) (hR : EncRegs s) : TailStep 1 s (isa.runBlock encTail1 s) := by
  rw [encTail1_split, Isa.runBlock_append]
  have h8 := tail1Pre_x8 s hR
  have hm := mem_block (is := tail1Pre) (by decide) s
  have h0 := x_block 0 (is := tail1Pre) (by decide) s
  have fr := frame_block (is := tail1Pre) (by decide) s
  generalize isa.runBlock tail1Pre s = s1 at h8 hm h0 fr
  refine ⟨?_, ?_, ?_⟩
  · simp only [Isa.runBlock, isa, step, State.setX]
    rw [hm, h0, h8]; simp [Mem.read, List.ofFn_succ]
  · simp [Isa.runBlock, isa, step, State.setX, h0]
  · rw [frame_block (is := [strw 8 0 0, addi 0 0 4]) (by decide) s1, fr]

set_option maxRecDepth 100000 in
theorem tail2_step (s : State) (hR : EncRegs s) : TailStep 2 s (isa.runBlock encTail2 s) := by
  rw [encTail2_split, Isa.runBlock_append]
  have h8 := tail2Pre_x8 s hR
  have hm := mem_block (is := tail2Pre) (by decide) s
  have h0 := x_block 0 (is := tail2Pre) (by decide) s
  have fr := frame_block (is := tail2Pre) (by decide) s
  generalize isa.runBlock tail2Pre s = s1 at h8 hm h0 fr
  refine ⟨?_, ?_, ?_⟩
  · simp only [Isa.runBlock, isa, step, State.setX]
    rw [hm, h0, h8]; simp [Mem.read, List.ofFn_succ]
  · simp [Isa.runBlock, isa, step, State.setX, h0]
  · rw [frame_block (is := [strw 8 0 0, addi 0 0 4]) (by decide) s1, fr]

end VB64.Arm
