import VB64.Arm.Safety
import VB64.MemLemmas
import VB64.SpecBlocks
import Std.Tactic.BVDecide

/-! # AArch64 encode: functional correctness -/

set_option linter.unusedSectionVars false

namespace VB64.Arm

variable [A : Alphabet]
open Instr

/-! ## Lane lemmas -/

def alphaT (j : Nat) : V := tableReg alphabet j

theorem tbl_alpha : ∀ b : Byte, b.toNat < 64 →
    tblLookup (alphaT 0) (alphaT 1) (alphaT 2) (alphaT 3) b 0 = enc6 (b.setWidth 6) := by
  decide_alphabet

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

def shufT (j : Nat) : V := tableReg encShuf j

/-- Registers holding constants across the encode loops. -/
structure EncRegs (s : State) : Prop where
  t0 : s.v 16 = alphaT 0
  t1 : s.v 17 = alphaT 1
  t2 : s.v 18 = alphaT 2
  t3 : s.v 19 = alphaT 3
  s0 : s.v 20 = shufT 0
  s1 : s.v 21 = shufT 1
  s2 : s.v 22 = shufT 2
  s3 : s.v 23 = shufT 3
  m63 : s.v 31 = fun _ => 63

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



/-! ## Frame facts for blocks, by a decidable check -/

def keepsEnc (i : Instr) : Bool :=
  (match writesX i with | some d => d.val != 3 | none => true) &&
  (match writesV i with
   | some (t, k) => (List.range k).all fun j => let r := (rAdd t j).val; !(16 ≤ r && r ≤ 23) && r != 31
   | none => true)

def encFrame (s : State) : (Fin 8 → V) × V × BitVec 64 :=
  (fun j => s.v (16 + Fin.ofNat 32 j.val), s.v 31, s.x 3)

theorem keepsEnc_sound : ∀ i, keepsEnc i = true → ∀ s, encFrame (step i s) = encFrame s := by
  intro i hi s
  simp only [keepsEnc, Bool.and_eq_true] at hi
  have hx : (step i s).x 3 = s.x 3 := by
    apply step_x_frame; intro hw; rw [hw] at hi; simp only [bne_iff_ne, ne_eq] at hi; exact hi.1 rfl
  have hv : ∀ r : Reg, (16 ≤ r.val ∧ r.val ≤ 23) ∨ r = 31 → (step i s).v r = s.v r := by
    intro r hr; apply step_v_frame; intro t k hw j hj heq
    rw [hw] at hi; simp only [List.all_eq_true, List.mem_range] at hi
    have := hi.2 j hj; rw [heq] at this
    rcases hr with hr | rfl
    · simp at this; omega
    · revert this; decide
  simp only [encFrame, Prod.mk.injEq]
  refine ⟨?_, ?_, hx⟩
  · funext j; apply hv; left; simp [Fin.val_add]; omega
  · exact hv 31 (Or.inr rfl)

theorem encRegs_of_frame {s s' : State} (h : encFrame s' = encFrame s) (hR : EncRegs s) : EncRegs s' := by
  simp only [encFrame, Prod.mk.injEq] at h
  obtain ⟨hv, h31, -⟩ := h
  have v := fun j => congrFun hv j
  exact {
    t0 := by have : s'.v 16 = s.v 16 := v 0; rw [this, hR.t0]
    t1 := by have : s'.v 17 = s.v 17 := v 1; rw [this, hR.t1]
    t2 := by have : s'.v 18 = s.v 18 := v 2; rw [this, hR.t2]
    t3 := by have : s'.v 19 = s.v 19 := v 3; rw [this, hR.t3]
    s0 := by have : s'.v 20 = s.v 20 := v 4; rw [this, hR.s0]
    s1 := by have : s'.v 21 = s.v 21 := v 5; rw [this, hR.s1]
    s2 := by have : s'.v 22 = s.v 22 := v 6; rw [this, hR.s2]
    s3 := by have : s'.v 23 = s.v 23 := v 7; rw [this, hR.s3]
    m63 := by rw [h31, hR.m63] }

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
  | .strb .. | .strh .. | .strw .. | .st3 .. | .st4 .. | .strq .. => false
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

/-- The tails write one final group and leave x1, x2 alone. -/
structure TailStep (pad : Bool) (c : Nat) (s s' : State) : Prop where
  mem : s'.mem = s.mem.write (s.x 0) (enc pad (s.mem.read (s.x 1) c))
  x0 : s'.x 0 = s.x 0 + BitVec.ofNat 64 (encCap pad c)
  frame : encFrame s' = encFrame s

theorem padChar_eq : padChar = 61 := by decide

/-! ## The shared vector core -/

/-- The sextet `encCore` computes for output lane `p` from input lanes in `a`. -/
def coreIdx (a b c d : V) (p : Fin 16) : Byte :=
  (ushlB (tblLookup a b c d (shufT 0 p) 0) (shufT 2 p) |||
   ushlB (tblLookup a b c d (shufT 1 p) 0) (shufT 3 p)) &&& 63

macro "core_tac" : tactic => `(tactic|
  (simp [coreIdx, shufT, tableReg, encShuf, tblLookup, ushlB]; try bv_decide))

theorem core_k0 (a b c d : V) (g : Nat) (hg : g < 4) :
    coreIdx a b c d ⟨4 * g, by omega⟩ = a ⟨3 * g, by omega⟩ >>> 2 := by
  rcases g with _ | _ | _ | _ | g
  all_goals first | omega | core_tac
theorem core_k1 (a b c d : V) (g : Nat) (hg : g < 4) :
    coreIdx a b c d ⟨4 * g + 1, by omega⟩ =
      ((a ⟨3 * g, by omega⟩ <<< 4) ||| (a ⟨3 * g + 1, by omega⟩ >>> 4)) &&& 63 := by
  rcases g with _ | _ | _ | _ | g
  all_goals first | omega | core_tac
theorem core_k2 (a b c d : V) (g : Nat) (hg : g < 4) :
    coreIdx a b c d ⟨4 * g + 2, by omega⟩ =
      ((a ⟨3 * g + 1, by omega⟩ <<< 2) ||| (a ⟨3 * g + 2, by omega⟩ >>> 6)) &&& 63 := by
  rcases g with _ | _ | _ | _ | g
  all_goals first | omega | core_tac
theorem core_k3 (a b c d : V) (g : Nat) (hg : g < 4) :
    coreIdx a b c d ⟨4 * g + 3, by omega⟩ = a ⟨3 * g + 2, by omega⟩ &&& 63 := by
  rcases g with _ | _ | _ | _ | g
  all_goals first | omega | core_tac

abbrev alphaL (b : Byte) : Byte := tblLookup (alphaT 0) (alphaT 1) (alphaT 2) (alphaT 3) b 0

theorem encCore_v6 (s : State) (hR : EncRegs s) :
    (isa.runBlock encCore s).v 6 = fun p => alphaL (coreIdx (s.v 0) (s.v 1) (s.v 2) (s.v 3) p) := by
  funext p
  simp only [encCore, Isa.runBlock, isa, step, State.setV, lane, rAdd]
  simp [hR.t0, hR.t1, hR.t2, hR.t3, hR.s0, hR.s1, hR.s2, hR.s3, hR.m63, coreIdx, lane, alphaL]

/-- Output lanes `4g..4g+3` are the encoding of input lanes `3g..3g+2`. -/
theorem core_group (a b c d : V) (g : Nat) (hg : g < 4) :
    [alphaL (coreIdx a b c d ⟨4 * g, by omega⟩), alphaL (coreIdx a b c d ⟨4 * g + 1, by omega⟩),
     alphaL (coreIdx a b c d ⟨4 * g + 2, by omega⟩), alphaL (coreIdx a b c d ⟨4 * g + 3, by omega⟩)] =
      encodeGroup (a ⟨3 * g, by omega⟩) (a ⟨3 * g + 1, by omega⟩) (a ⟨3 * g + 2, by omega⟩) := by
  rw [core_k0 _ _ _ _ _ hg, core_k1 _ _ _ _ _ hg, core_k2 _ _ _ _ _ hg, core_k3 _ _ _ _ _ hg]
  generalize a ⟨3 * g, _⟩ = x
  generalize a ⟨3 * g + 1, _⟩ = y
  generalize a ⟨3 * g + 2, _⟩ = z
  rw [alphaL, alphaL, alphaL, alphaL, enc_lane0 x y z, enc_lane1 x y z, enc_lane2 x y z, enc_lane3 x y z]
  simp [encodeGroup]

theorem leBytes_cat (a b c d : Byte) :
    leBytes ((d ++ c ++ b ++ a).setWidth 64 : BitVec 64) 4 = [a, b, c, d] := by
  simp only [leBytes, List.ofFn_succ, List.ofFn_zero, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> bv_decide

/-! ## Vector block for 12 bytes -/

def vec12Pre : List Instr := encVec12.take 8
theorem encVec12_split : encVec12 = vec12Pre ++ [strq 6 0, addi 0 0 16, addi 1 1 12, subi 2 2 12] := rfl
theorem vec12Pre_split : vec12Pre = [ldrq 0 1] ++ encCore := rfl

theorem vec12_v6 (s : State) (hR : EncRegs s) :
    List.ofFn ((isa.runBlock vec12Pre s).v 6) = VB64.encode (s.mem.read (s.x 1) 12) := by
  rw [vec12Pre_split, Isa.runBlock_append]
  have fr := frame_block (is := [ldrq 0 1]) (by decide) s
  generalize hs1 : isa.runBlock [ldrq 0 1] s = s1 at fr
  have h0 : s1.v 0 = fun i => s.mem (s.x 1 + BitVec.ofNat 64 i.val) := by
    rw [← hs1]; simp [Isa.runBlock, isa, step, State.setV]
  rw [encCore_v6 s1 (encRegs_of_frame fr hR), h0]
  apply eq_encode_of _ _ 4 (by simp) (by simp)
  intro i hi j hj hp
  simp only [List.getElem_ofFn]
  have := congrArg (fun l => l.getD j 0) (core_group (fun i => s.mem (s.x 1 + BitVec.ofNat 64 i.val))
    (s1.v 1) (s1.v 2) (s1.v 3) i hi)
  simp only [grp, Mem.read_getD _ _ 12 _ (by omega : 3 * i < 12),
    Mem.read_getD _ _ 12 _ (by omega : 3 * i + 1 < 12), Mem.read_getD _ _ 12 _ (by omega : 3 * i + 2 < 12)]
  rw [← this]
  obtain _ | _ | _ | _ | j := j
  · rfl
  · rfl
  · rfl
  · rfl
  · omega

set_option maxRecDepth 100000 in
theorem vec12_step (s : State) (hR : EncRegs s) : EncStep 12 s (isa.runBlock encVec12 s) := by
  rw [encVec12_split, Isa.runBlock_append]
  have h6 := vec12_v6 s hR
  have hm := mem_block (is := vec12Pre) (by decide) s
  have h0 := x_block 0 (is := vec12Pre) (by decide) s
  have h1 := x_block 1 (is := vec12Pre) (by decide) s
  have h2 := x_block 2 (is := vec12Pre) (by decide) s
  have fr := frame_block (is := vec12Pre) (by decide) s
  generalize isa.runBlock vec12Pre s = s1 at h6 hm h0 h1 h2 fr
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [Isa.runBlock, isa, step, State.setX]
    rw [hm, h0, h6]
  · simp [Isa.runBlock, isa, step, State.setX, h0]
  · simp [Isa.runBlock, isa, step, State.setX, h1]
  · simp [Isa.runBlock, isa, step, State.setX, h2]
  · rw [frame_block (is := [strq 6 0, addi 0 0 16, addi 1 1 12, subi 2 2 12]) (by decide) s1, fr]

/-! ## One group, and the tails -/

/-- After `insw 0 5`, lanes 0..2 of v0 hold bytes 0..2 of x5. -/
theorem core_g0 (s : State) (hR : EncRegs s) (x y z : Byte)
    (h0 : s.v 0 0 = x) (h1 : s.v 0 1 = y) (h2 : s.v 0 2 = z) :
    [(isa.runBlock encCore s).v 6 0, (isa.runBlock encCore s).v 6 1,
     (isa.runBlock encCore s).v 6 2, (isa.runBlock encCore s).v 6 3] = encodeGroup x y z := by
  rw [encCore_v6 s hR]
  have := core_group (s.v 0) (s.v 1) (s.v 2) (s.v 3) 0 (by omega)
  simp only [Nat.mul_zero, Nat.zero_add] at this
  rw [← h0, ← h1, ← h2]; exact this

def scalarLoad : List Instr := encScalarBody.take 8
theorem encScalarBody_split :
    encScalarBody = scalarLoad ++ encCore ++ [umovw 8 6, strw 8 0 0, addi 0 0 4, addi 1 1 3, subi 2 2 3] := rfl

set_option maxRecDepth 100000 in
theorem scalarLoad_v0 (s : State) :
    (isa.runBlock scalarLoad s).v 0 0 = s.mem (s.x 1) ∧
    (isa.runBlock scalarLoad s).v 0 1 = s.mem (s.x 1 + 1) ∧
    (isa.runBlock scalarLoad s).v 0 2 = s.mem (s.x 1 + 2) := by
  simp [scalarLoad, encScalarBody, Isa.runBlock, isa, step, State.setX, State.setV]
  generalize s.mem (s.x 1) = a
  generalize s.mem (s.x 1 + 1) = b
  generalize s.mem (s.x 1 + 2) = c
  refine ⟨?_, ?_, ?_⟩ <;> bv_decide

set_option maxRecDepth 100000 in
theorem scalar_step (s : State) (hR : EncRegs s) : EncStep 3 s (isa.runBlock encScalarBody s) := by
  rw [encScalarBody_split, Isa.runBlock_append, Isa.runBlock_append]
  obtain ⟨a0, a1, a2⟩ := scalarLoad_v0 s
  have hm := mem_block (is := scalarLoad) (by decide) s
  have h0 := x_block 0 (is := scalarLoad) (by decide) s
  have h1 := x_block 1 (is := scalarLoad) (by decide) s
  have h2 := x_block 2 (is := scalarLoad) (by decide) s
  have fr := frame_block (is := scalarLoad) (by decide) s
  generalize isa.runBlock scalarLoad s = s1 at a0 a1 a2 hm h0 h1 h2 fr
  have g := core_g0 s1 (encRegs_of_frame fr hR) _ _ _ a0 a1 a2
  have hm' := mem_block (is := encCore) (by decide) s1
  have h0' := x_block 0 (is := encCore) (by decide) s1
  have h1' := x_block 1 (is := encCore) (by decide) s1
  have h2' := x_block 2 (is := encCore) (by decide) s1
  have fr' := frame_block (is := encCore) (by decide) s1
  generalize isa.runBlock encCore s1 = s2 at g hm' h0' h1' h2' fr'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [Isa.runBlock, isa, step, State.setX]
    simp only [ite_true, show (0 : Reg) ≠ 8 by decide, ite_false]
    rw [leBytes_cat, g, hm', hm, h0', h0, Mem.read3]; simp [VB64.encode]
  · simp [Isa.runBlock, isa, step, State.setX, h0, h0']
  · simp [Isa.runBlock, isa, step, State.setX, h1, h1']
  · simp [Isa.runBlock, isa, step, State.setX, h2, h2']
  · rw [frame_block (is := [umovw 8 6, strw 8 0 0, addi 0 0 4, addi 1 1 3, subi 2 2 3]) (by decide) s2, fr', fr]

def tail1Fin : List Instr := [umovw 8 6, andm 8 8 16] ++ padPair
def tail2Fin : List Instr := [umovw 8 6, andm 8 8 24, movz 7 0x3d, lsli 7 7 24, orr 8 8 7]
theorem encTail1_split :
    encTail1 = [ldrb 5 1 0, insw 0 5] ++ encCore ++ tail1Fin ++ [strw 8 0 0, addi 0 0 4] := rfl
theorem encTail2_split :
    encTail2 = [ldrb 5 1 0, ldrb 6 1 1, lsli 6 6 8, orr 5 5 6, insw 0 5] ++ encCore ++ tail2Fin ++
      [strw 8 0 0, addi 0 0 4] := rfl

theorem tail1Fin_x8 (s : State) :
    leBytes ((isa.runBlock tail1Fin s).x 8) 4 = [s.v 6 0, s.v 6 1, 61, 61] := by
  simp [tail1Fin, padPair, Isa.runBlock, isa, step, State.setX, leBytes, List.ofFn_succ]
  generalize s.v 6 0 = a; generalize s.v 6 1 = b; generalize s.v 6 2 = c; generalize s.v 6 3 = d
  refine ⟨?_, ?_, ?_, ?_⟩ <;> bv_decide

theorem tail2Fin_x8 (s : State) :
    leBytes ((isa.runBlock tail2Fin s).x 8) 4 = [s.v 6 0, s.v 6 1, s.v 6 2, 61] := by
  simp [tail2Fin, Isa.runBlock, isa, step, State.setX, leBytes, List.ofFn_succ]
  generalize s.v 6 0 = a; generalize s.v 6 1 = b; generalize s.v 6 2 = c; generalize s.v 6 3 = d
  refine ⟨?_, ?_, ?_, ?_⟩ <;> bv_decide

theorem tail1Load_v0 (s : State) :
    (isa.runBlock [ldrb 5 1 0, insw 0 5] s).v 0 0 = s.mem (s.x 1) ∧
    (isa.runBlock [ldrb 5 1 0, insw 0 5] s).v 0 1 = 0 ∧
    (isa.runBlock [ldrb 5 1 0, insw 0 5] s).v 0 2 = 0 := by
  simp [Isa.runBlock, isa, step, State.setX, State.setV]
  generalize s.mem (s.x 1) = a
  refine ⟨?_, ?_, ?_⟩ <;> bv_decide

theorem tail2Load_v0 (s : State) :
    (isa.runBlock [ldrb 5 1 0, ldrb 6 1 1, lsli 6 6 8, orr 5 5 6, insw 0 5] s).v 0 0 = s.mem (s.x 1) ∧
    (isa.runBlock [ldrb 5 1 0, ldrb 6 1 1, lsli 6 6 8, orr 5 5 6, insw 0 5] s).v 0 1 = s.mem (s.x 1 + 1) ∧
    (isa.runBlock [ldrb 5 1 0, ldrb 6 1 1, lsli 6 6 8, orr 5 5 6, insw 0 5] s).v 0 2 = 0 := by
  simp [Isa.runBlock, isa, step, State.setX, State.setV]
  generalize s.mem (s.x 1) = a
  generalize s.mem (s.x 1 + 1) = b
  refine ⟨?_, ?_, ?_⟩ <;> bv_decide

set_option maxRecDepth 100000 in
theorem tail1_step (s : State) (hR : EncRegs s) : TailStep true 1 s (isa.runBlock encTail1 s) := by
  rw [encTail1_split, Isa.runBlock_append, Isa.runBlock_append, Isa.runBlock_append]
  obtain ⟨a0, a1, a2⟩ := tail1Load_v0 s
  have hm := mem_block (is := [ldrb 5 1 0, insw 0 5]) (by decide) s
  have h0 := x_block 0 (is := [ldrb 5 1 0, insw 0 5]) (by decide) s
  have h1 := x_block 1 (is := [ldrb 5 1 0, insw 0 5]) (by decide) s
  have fr := frame_block (is := [ldrb 5 1 0, insw 0 5]) (by decide) s
  generalize isa.runBlock [ldrb 5 1 0, insw 0 5] s = s1 at a0 a1 a2 hm h0 h1 fr
  have g := core_g0 s1 (encRegs_of_frame fr hR) _ _ _ a0 a1 a2
  have hm' := mem_block (is := encCore) (by decide) s1
  have h0' := x_block 0 (is := encCore) (by decide) s1
  have fr' := frame_block (is := encCore) (by decide) s1
  generalize isa.runBlock encCore s1 = s2 at g hm' h0' fr'
  have h8 := tail1Fin_x8 s2
  have hm'' := mem_block (is := tail1Fin) (by decide) s2
  have h0'' := x_block 0 (is := tail1Fin) (by decide) s2
  have fr'' := frame_block (is := tail1Fin) (by decide) s2
  generalize isa.runBlock tail1Fin s2 = s3 at h8 hm'' h0'' fr''
  refine ⟨?_, ?_, ?_⟩
  · simp only [Isa.runBlock, isa, step, State.setX]
    rw [h8, hm'', hm', hm, h0'', h0', h0]
    simp only [Mem.read, List.ofFn_succ, List.ofFn_zero, enc, if_true, VB64.encode, padChar_eq]
    simp at g ⊢
    rw [← g]; rfl
  · simp [Isa.runBlock, isa, step, State.setX, encCap, h0, h0', h0'']
  · rw [frame_block (is := [strw 8 0 0, addi 0 0 4]) (by decide) s3, fr'', fr', fr]

set_option maxRecDepth 100000 in
theorem tail2_step (s : State) (hR : EncRegs s) : TailStep true 2 s (isa.runBlock encTail2 s) := by
  rw [encTail2_split, Isa.runBlock_append, Isa.runBlock_append, Isa.runBlock_append]
  obtain ⟨a0, a1, a2⟩ := tail2Load_v0 s
  have hm := mem_block (is := [ldrb 5 1 0, ldrb 6 1 1, lsli 6 6 8, orr 5 5 6, insw 0 5]) (by decide) s
  have h0 := x_block 0 (is := [ldrb 5 1 0, ldrb 6 1 1, lsli 6 6 8, orr 5 5 6, insw 0 5]) (by decide) s
  have fr := frame_block (is := [ldrb 5 1 0, ldrb 6 1 1, lsli 6 6 8, orr 5 5 6, insw 0 5]) (by decide) s
  generalize isa.runBlock [ldrb 5 1 0, ldrb 6 1 1, lsli 6 6 8, orr 5 5 6, insw 0 5] s = s1 at a0 a1 a2 hm h0 fr
  have g := core_g0 s1 (encRegs_of_frame fr hR) _ _ _ a0 a1 a2
  have hm' := mem_block (is := encCore) (by decide) s1
  have h0' := x_block 0 (is := encCore) (by decide) s1
  have fr' := frame_block (is := encCore) (by decide) s1
  generalize isa.runBlock encCore s1 = s2 at g hm' h0' fr'
  have h8 := tail2Fin_x8 s2
  have hm'' := mem_block (is := tail2Fin) (by decide) s2
  have h0'' := x_block 0 (is := tail2Fin) (by decide) s2
  have fr'' := frame_block (is := tail2Fin) (by decide) s2
  generalize isa.runBlock tail2Fin s2 = s3 at h8 hm'' h0'' fr''
  refine ⟨?_, ?_, ?_⟩
  · simp only [Isa.runBlock, isa, step, State.setX]
    rw [h8, hm'', hm', hm, h0'', h0', h0]
    simp only [Mem.read, List.ofFn_succ, List.ofFn_zero, enc, if_true, VB64.encode, padChar_eq]
    simp at g ⊢
    rw [← g]; rfl
  · simp [Isa.runBlock, isa, step, State.setX, encCap, h0, h0', h0'']
  · rw [frame_block (is := [strw 8 0 0, addi 0 0 4]) (by decide) s3, fr'', fr', fr]

/-! ### Without padding -/

theorem leBytes2 (a b c d : Byte) :
    leBytes ((d ++ c ++ b ++ a).setWidth 64 : BitVec 64) 2 = [a, b] := by
  simp only [leBytes, List.ofFn_succ, List.ofFn_zero, List.cons.injEq, and_true]
  refine ⟨?_, ?_⟩ <;> bv_decide

theorem leBytes_hi (a b c d : Byte) :
    leBytes ((d ++ c ++ b ++ a).setWidth 64 >>> 16 : BitVec 64) 1 = [c] := by
  simp only [leBytes, List.ofFn_succ, List.ofFn_zero, List.cons.injEq, and_true]
  bv_decide

def raw1Fin : List Instr := [umovw 8 6, strh 8 0 0, addi 0 0 2]
def raw2Fin : List Instr := [umovw 8 6, strh 8 0 0, lsri 8 8 16, strb 8 0 2, addi 0 0 3]
theorem encTail1Raw_split : encTail1Raw = [ldrb 5 1 0, insw 0 5] ++ encCore ++ raw1Fin := rfl
theorem encTail2Raw_split :
    encTail2Raw = [ldrb 5 1 0, ldrb 6 1 1, lsli 6 6 8, orr 5 5 6, insw 0 5] ++ encCore ++ raw2Fin := rfl

set_option maxRecDepth 100000 in
theorem raw1_step (s : State) (hR : EncRegs s) : TailStep false 1 s (isa.runBlock encTail1Raw s) := by
  rw [encTail1Raw_split, Isa.runBlock_append, Isa.runBlock_append]
  obtain ⟨a0, a1, a2⟩ := tail1Load_v0 s
  have hm := mem_block (is := [ldrb 5 1 0, insw 0 5]) (by decide) s
  have h0 := x_block 0 (is := [ldrb 5 1 0, insw 0 5]) (by decide) s
  have fr := frame_block (is := [ldrb 5 1 0, insw 0 5]) (by decide) s
  generalize isa.runBlock [ldrb 5 1 0, insw 0 5] s = s1 at a0 a1 a2 hm h0 fr
  have g := core_g0 s1 (encRegs_of_frame fr hR) _ _ _ a0 a1 a2
  have hm' := mem_block (is := encCore) (by decide) s1
  have h0' := x_block 0 (is := encCore) (by decide) s1
  have fr' := frame_block (is := encCore) (by decide) s1
  generalize isa.runBlock encCore s1 = s2 at g hm' h0' fr'
  refine ⟨?_, ?_, ?_⟩
  · simp only [raw1Fin, Isa.runBlock, isa, step, State.setX]
    simp only [ite_true, show (0 : Reg) ≠ 8 by decide, ite_false, BitVec.add_zero]
    rw [leBytes2, hm', hm, h0', h0]
    simp only [Mem.read, List.ofFn_succ, List.ofFn_zero, enc, Bool.false_eq_true, if_false, VB64.encodeRaw]
    simp at g ⊢
    rw [← g]; rfl
  · simp [raw1Fin, Isa.runBlock, isa, step, State.setX, encCap, h0, h0']
  · rw [frame_block (is := raw1Fin) (by decide) s2, fr', fr]

set_option maxRecDepth 100000 in
theorem raw2_step (s : State) (hR : EncRegs s) : TailStep false 2 s (isa.runBlock encTail2Raw s) := by
  rw [encTail2Raw_split, Isa.runBlock_append, Isa.runBlock_append]
  obtain ⟨a0, a1, a2⟩ := tail2Load_v0 s
  have hm := mem_block (is := [ldrb 5 1 0, ldrb 6 1 1, lsli 6 6 8, orr 5 5 6, insw 0 5]) (by decide) s
  have h0 := x_block 0 (is := [ldrb 5 1 0, ldrb 6 1 1, lsli 6 6 8, orr 5 5 6, insw 0 5]) (by decide) s
  have fr := frame_block (is := [ldrb 5 1 0, ldrb 6 1 1, lsli 6 6 8, orr 5 5 6, insw 0 5]) (by decide) s
  generalize isa.runBlock [ldrb 5 1 0, ldrb 6 1 1, lsli 6 6 8, orr 5 5 6, insw 0 5] s = s1 at a0 a1 a2 hm h0 fr
  have g := core_g0 s1 (encRegs_of_frame fr hR) _ _ _ a0 a1 a2
  have hm' := mem_block (is := encCore) (by decide) s1
  have h0' := x_block 0 (is := encCore) (by decide) s1
  have fr' := frame_block (is := encCore) (by decide) s1
  generalize isa.runBlock encCore s1 = s2 at g hm' h0' fr'
  refine ⟨?_, ?_, ?_⟩
  · simp only [raw2Fin, Isa.runBlock, isa, step, State.setX]
    simp only [ite_true, show (0 : Reg) ≠ 8 by decide, ite_false, BitVec.add_zero]
    rw [leBytes2, leBytes_hi, hm', hm, h0', h0]
    have w := Mem.write_append s.mem (s.x 0) [s2.v 6 0, s2.v 6 1] [s2.v 6 2] (by simp)
    simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at w
    rw [w]
    simp only [Mem.read, List.ofFn_succ, List.ofFn_zero, enc, Bool.false_eq_true, if_false, VB64.encodeRaw]
    simp at g ⊢
    rw [← g]; rfl
  · simp [raw2Fin, Isa.runBlock, isa, step, State.setX, encCap, h0, h0']
  · rw [frame_block (is := raw2Fin) (by decide) s2, fr', fr]

theorem tail_step (pad : Bool) (r : Nat) (hr : r = 1 ∨ r = 2) (s : State) (hR : EncRegs s) :
    TailStep pad r s (isa.runBlock (encTail pad r) s) := by
  rcases hr with rfl | rfl <;> cases pad
  · exact raw1_step s hR
  · exact tail1_step s hR
  · exact raw2_step s hR
  · exact tail2_step s hR

end VB64.Arm
