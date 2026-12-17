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

end VB64.Arm
