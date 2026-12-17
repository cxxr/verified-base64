import VB64.Arm.EncodeMain

/-! # AArch64 decode: block lemmas -/

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace VB64.Arm
open Instr

def loT (j : Nat) : V := tableReg tableLo j
def hiT (j : Nat) : V := tableReg tableHi j

/-- The sextet (or marker) the NEON lookup produces for a char. -/
def laneVal (c : Byte) : Byte :=
  tblLookup (hiT 0) (hiT 1) (hiT 2) (hiT 3) (c - 64) (tblLookup (loT 0) (loT 1) (loT 2) (loT 3) c 0#8)

theorem laneVal_def (c : Byte) : laneVal c =
    tblLookup (hiT 0) (hiT 1) (hiT 2) (hiT 3) (c - 64) (tblLookup (loT 0) (loT 1) (loT 2) (loT 3) c 0#8) := rfl

theorem laneVal_ok : ∀ c : Byte, qok c = true → laneVal c = (qval c).setWidth 8 := by decide

theorem laneVal_msb : ∀ c : Byte, (laneVal c ||| c).msb = !qok c := by decide

theorem pack0 (a b c d : BitVec 6) :
    ((a.setWidth 8 <<< 2) ||| (b.setWidth 8 >>> 4)) = (bytesOf (a ++ b ++ c ++ d)).getD 0 0 := by
  simp only [bytesOf, List.getD_cons_zero]; bv_decide
theorem pack1 (a b c d : BitVec 6) :
    ((b.setWidth 8 <<< 4) ||| (c.setWidth 8 >>> 2)) = (bytesOf (a ++ b ++ c ++ d)).getD 1 0 := by
  simp only [bytesOf, List.getD_cons_succ, List.getD_cons_zero]; bv_decide
theorem pack2 (a b c d : BitVec 6) :
    ((c.setWidth 8 <<< 6) ||| d.setWidth 8) = (bytesOf (a ++ b ++ c ++ d)).getD 2 0 := by
  simp only [bytesOf, List.getD_cons_succ, List.getD_cons_zero]; bv_decide

structure DecRegs (s : State) : Prop where
  l0 : s.v 16 = loT 0
  l1 : s.v 17 = loT 1
  l2 : s.v 18 = loT 2
  l3 : s.v 19 = loT 3
  h0 : s.v 20 = hiT 0
  h1 : s.v 21 = hiT 1
  h2 : s.v 22 = hiT 2
  h3 : s.v 23 = hiT 3
  k64 : s.v 24 = fun _ => 64

def decNeonPre : List Instr := decNeonBody.take (decNeonBody.length - 2)
theorem decNeonBody_split : decNeonBody = decNeonPre ++ [st3 0 0, subi 2 2 64] := rfl

/-- Char `k` of the 64-char NEON block. -/
abbrev mc (s : State) (k : Nat) : Byte := s.mem (s.x 1 + BitVec.ofNat 64 k)

macro "dneon_simp" : tactic => `(tactic|
  simp [decNeonPre, decNeonBody, decLane, Isa.runBlock, isa, step, ldN, State.setX, State.setV,
    State.setVs, rAdd, List.ofFn_succ, lane])

section
variable (s : State) (hR : DecRegs s)
include hR

theorem decPre_v0 : (isa.runBlock decNeonPre s).v 0 = fun i =>
    (laneVal (mc s (4 * i.val)) <<< 2) ||| (laneVal (mc s (4 * i.val + 1)) >>> 4) := by
  dneon_simp; funext i
  simp only [lane, mc, hR.l0, hR.l1, hR.l2, hR.l3, hR.h0, hR.h1, hR.h2, hR.h3, hR.k64, ← laneVal_def]
theorem decPre_v1 : (isa.runBlock decNeonPre s).v 1 = fun i =>
    (laneVal (mc s (4 * i.val + 1)) <<< 4) ||| (laneVal (mc s (4 * i.val + 2)) >>> 2) := by
  dneon_simp; funext i
  simp only [lane, mc, hR.l0, hR.l1, hR.l2, hR.l3, hR.h0, hR.h1, hR.h2, hR.h3, hR.k64, ← laneVal_def]
theorem decPre_v2 : (isa.runBlock decNeonPre s).v 2 = fun i =>
    (laneVal (mc s (4 * i.val + 2)) <<< 6) ||| laneVal (mc s (4 * i.val + 3)) := by
  dneon_simp; funext i
  simp only [lane, mc, hR.l0, hR.l1, hR.l2, hR.l3, hR.h0, hR.h1, hR.h2, hR.h3, hR.k64, ← laneVal_def]
theorem decPre_v25 : (isa.runBlock decNeonPre s).v 25 = fun i =>
    s.v 25 i ||| laneVal (mc s (4 * i.val)) ||| mc s (4 * i.val) |||
      laneVal (mc s (4 * i.val + 1)) ||| mc s (4 * i.val + 1) |||
      laneVal (mc s (4 * i.val + 2)) ||| mc s (4 * i.val + 2) |||
      laneVal (mc s (4 * i.val + 3)) ||| mc s (4 * i.val + 3) := by
  dneon_simp; funext i
  simp only [lane, mc, hR.l0, hR.l1, hR.l2, hR.l3, hR.h0, hR.h1, hR.h2, hR.h3, hR.k64, ← laneVal_def]
end

theorem decPre_mem (s : State) : (isa.runBlock decNeonPre s).mem = s.mem :=
  mem_block (by decide) s
theorem decPre_x0 (s : State) : (isa.runBlock decNeonPre s).x 0 = s.x 0 :=
  x_block 0 (by decide) s
theorem decPre_x1 (s : State) : (isa.runBlock decNeonPre s).x 1 = s.x 1 + 64 := by
  dneon_simp
theorem decPre_x2 (s : State) : (isa.runBlock decNeonPre s).x 2 = s.x 2 :=
  x_block 2 (by decide) s

theorem laneVal_msb' : ∀ c : Byte, ((laneVal c).msb || c.msb) = !qok c := by decide

/-- The 48 bytes a NEON block stores for 64 chars. -/
def neonOut (m : Mem) (a : BitVec 64) : List Byte :=
  List.ofFn (n := 48) fun p =>
    let i := p.val / 3
    let l k := laneVal (m (a + BitVec.ofNat 64 (4 * i + k)))
    match p.val % 3 with
    | 0 => (l 0 <<< 2) ||| (l 1 >>> 4)
    | 1 => (l 1 <<< 4) ||| (l 2 >>> 2)
    | _ => (l 2 <<< 6) ||| l 3

theorem decNeon_mem (s : State) (hR : DecRegs s) :
    (isa.runBlock decNeonBody s).mem = s.mem.write (s.x 0) (neonOut s.mem (s.x 1)) := by
  rw [decNeonBody_split, Isa.runBlock_append]
  have hm := decPre_mem s; have h0 := decPre_x0 s
  have hv0 := decPre_v0 s hR; have hv1 := decPre_v1 s hR; have hv2 := decPre_v2 s hR
  generalize isa.runBlock decNeonPre s = s1 at hm h0 hv0 hv1 hv2
  simp only [Isa.runBlock, isa, step, stN, State.setX]
  rw [hm, h0]
  congr 1
  apply List.ext_getElem (by simp [neonOut])
  intro p h1 h2
  simp only [List.getElem_ofFn, neonOut]
  have hp : p % 3 < 3 := Nat.mod_lt _ (by omega)
  have e2 : p / 3 % 16 = p / 3 := Nat.mod_eq_of_lt (by simp at h1; omega)
  generalize hk : p % 3 = k at hp
  obtain _ | _ | _ | k := k
  · simp only [rAdd, show (0 : Reg) + Fin.ofNat 32 0 = 0 from rfl, hv0, e2, mc, Nat.add_zero]
  · simp only [rAdd, show (0 : Reg) + Fin.ofNat 32 1 = 1 from rfl, hv1, e2, mc]
  · simp only [rAdd, show (0 : Reg) + Fin.ofNat 32 2 = 2 from rfl, hv2, e2, mc]
  · omega

theorem neonOut_spec (m : Mem) (a : BitVec 64) (h : (m.read a 64).all qok = true) :
    neonOut m a = VB64.decodeBody (m.read a 64) := by
  apply eq_decodeBody_of _ _ 16 (by simp [Mem.read_length]) (by simp [neonOut])
  intro i hi j hj hp
  have hc : ∀ k < 4, qok (m (a + BitVec.ofNat 64 (4 * i + k))) = true := by
    intro k hk
    have := List.all_eq_true.mp h _ (List.getElem_mem (l := m.read a 64) (n := 4 * i + k) (by simp [Mem.read_length]; omega))
    rwa [Mem.read_getElem] at this
  simp only [neonOut, List.getElem_ofFn, dgrp, quadBytes,
    Mem.read_getD _ _ 64 _ (by omega : 4 * i < 64), Mem.read_getD _ _ 64 _ (by omega : 4 * i + 1 < 64),
    Mem.read_getD _ _ 64 _ (by omega : 4 * i + 2 < 64), Mem.read_getD _ _ 64 _ (by omega : 4 * i + 3 < 64)]
  have e1 : (3 * i + j) / 3 = i := by omega
  have e2 : (3 * i + j) % 3 = j := by omega
  simp only [e1, e2]
  rw [laneVal_ok _ (by simpa using hc 0 (by omega)), laneVal_ok _ (hc 1 (by omega)),
    laneVal_ok _ (hc 2 (by omega)), laneVal_ok _ (hc 3 (by omega))]
  obtain _ | _ | _ | j := j
  · exact pack0 ..
  · exact pack1 ..
  · exact pack2 ..
  · omega

theorem decNeon_v25 (s : State) (hR : DecRegs s) (i : Fin 16) :
    ((isa.runBlock decNeonBody s).v 25 i).msb =
      ((s.v 25 i).msb || !qok (mc s (4 * i.val)) || !qok (mc s (4 * i.val + 1)) ||
        !qok (mc s (4 * i.val + 2)) || !qok (mc s (4 * i.val + 3))) := by
  rw [decNeonBody_split, Isa.runBlock_append]
  have h := decPre_v25 s hR
  have e : ∀ s', (isa.runBlock [st3 0 0, subi 2 2 64] s').v 25 = s'.v 25 := fun s' => by
    simp [Isa.runBlock, isa, step, stN, State.setX]
  rw [e, h]
  simp only [BitVec.msb_or]
  have h0 := laneVal_msb' (mc s (4 * i.val)); have h1 := laneVal_msb' (mc s (4 * i.val + 1))
  have h2 := laneVal_msb' (mc s (4 * i.val + 2)); have h3 := laneVal_msb' (mc s (4 * i.val + 3))
  revert h0 h1 h2 h3
  generalize (laneVal (mc s (4 * i.val))).msb = a0; generalize (mc s (4 * i.val)).msb = b0
  generalize (laneVal (mc s (4 * i.val + 1))).msb = a1; generalize (mc s (4 * i.val + 1)).msb = b1
  generalize (laneVal (mc s (4 * i.val + 2))).msb = a2; generalize (mc s (4 * i.val + 2)).msb = b2
  generalize (laneVal (mc s (4 * i.val + 3))).msb = a3; generalize (mc s (4 * i.val + 3)).msb = b3
  generalize qok (mc s (4 * i.val)) = q0; generalize qok (mc s (4 * i.val + 1)) = q1
  generalize qok (mc s (4 * i.val + 2)) = q2; generalize qok (mc s (4 * i.val + 3)) = q3
  generalize (s.v 25 i).msb = v
  intro h0 h1 h2 h3
  have e0 : q0 = !(a0 || b0) := by rw [h0]; simp
  have e1 : q1 = !(a1 || b1) := by rw [h1]; simp
  have e2 : q2 = !(a2 || b2) := by rw [h2]; simp
  have e3 : q3 = !(a3 || b3) := by rw [h3]; simp
  subst e0 e1 e2 e3
  cases a0 <;> cases b0 <;> cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> cases a3 <;> cases b3 <;> simp

theorem decNeon_x (s : State) :
    (isa.runBlock decNeonBody s).x 0 = s.x 0 + 48 ∧ (isa.runBlock decNeonBody s).x 1 = s.x 1 + 64 ∧
    (isa.runBlock decNeonBody s).x 2 = s.x 2 - 64 := by
  rw [decNeonBody_split, Isa.runBlock_append]
  have h0 := decPre_x0 s; have h1 := decPre_x1 s; have h2 := decPre_x2 s
  generalize isa.runBlock decNeonPre s = s1 at h0 h1 h2
  simp [Isa.runBlock, isa, step, stN, State.setX, h0, h1, h2]

end VB64.Arm
