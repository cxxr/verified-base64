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

/-! ## Scalar decode -/

@[simp] theorem setX_x_self (s : State) (d : Reg) (val) : (s.setX d val).x d = val := by
  simp [State.setX]
@[simp] theorem setX_mem (s : State) (d : Reg) (val) : (s.setX d val).mem = s.mem := rfl

def clsErr (c : Byte) : BitVec 64 := if qok c then 0 else BitVec.allOnes 64

set_option maxRecDepth 100000 in
theorem classify_7 (s : State) (c : Byte) (h5 : s.x 5 = c.setWidth 64) :
    (isa.runBlock decClassify s).x 7 = (qval c).setWidth 64 := by
  simp [decClassify, Isa.runBlock, isa, step, State.setX, h5]
  clear h5; revert c; decide

set_option maxRecDepth 100000 in
theorem classify_8 (s : State) (c : Byte) (h5 : s.x 5 = c.setWidth 64) :
    (isa.runBlock decClassify s).x 8 = clsErr c := by
  simp [decClassify, Isa.runBlock, isa, step, State.setX, h5, clsErr]
  clear h5; revert c; decide

def writesIn (ws : List Reg) (i : Instr) : Bool :=
  match writesX i with | some d => ws.contains d | none => true

theorem x_block_set (ws : List Reg) {is : List Instr} (h : is.all (writesIn ws) = true) (s : State)
    (r : Reg) (hr : r ∉ ws) : (isa.runBlock is s).x r = s.x r := by
  have := isa.runBlock_preserves (fun s => fun r => if r ∈ ws then 0 else s.x r) (writesIn ws)
    (fun i hi s => by
      funext r; split
      · rfl
      · apply step_x_frame; intro hw; simp [writesIn, hw] at hi; contradiction) is h s
  have := congrFun this r; simpa [hr] using this

def noV (i : Instr) : Bool := writesV i == none

theorem v_block {is : List Instr} (h : is.all noV = true) (s : State) : (isa.runBlock is s).v = s.v :=
  isa.runBlock_preserves (fun s => s.v) noV
    (fun i hi s => by
      funext r; apply step_v_frame; intro t k hw; simp [noV, hw] at hi) is h s

/-- Load and classify char `k`. -/
def clsBlock (k : Nat) : List Instr := [ldrb 5 1 k] ++ decClassify

abbrev chr (s : State) (k : Nat) : Byte := s.mem (s.x 1 + BitVec.ofNat 64 k)

theorem clsBlock_spec (s : State) (k : Nat) :
    (isa.runBlock (clsBlock k) s).x 7 = (qval (chr s k)).setWidth 64 ∧
    (isa.runBlock (clsBlock k) s).x 8 = clsErr (chr s k) := by
  simp only [clsBlock, Isa.runBlock_append]
  have h5 : (isa.runBlock [ldrb 5 1 k] s).x 5 = (chr s k).setWidth 64 := by
    simp [Isa.runBlock, isa, step, State.setX]
  exact ⟨classify_7 _ _ h5, classify_8 _ _ h5⟩

theorem clsBlock_x (s : State) (k : Nat) (r : Reg) (hr : r ∉ [5, 7, 8, 9, 10, 11]) :
    (isa.runBlock (clsBlock k) s).x r = s.x r :=
  x_block_set _ (by simp [clsBlock, decClassify, writesIn, writesX]) s r hr
theorem clsBlock_mem (s : State) (k : Nat) : (isa.runBlock (clsBlock k) s).mem = s.mem :=
  mem_block (by simp [clsBlock, decClassify, noStore]) s
theorem clsBlock_v (s : State) (k : Nat) : (isa.runBlock (clsBlock k) s).v = s.v :=
  v_block (by simp [clsBlock, decClassify, noV, writesV]) s

def accChar : List Instr := [orr 6 6 8, lsli 17 17 6, orr 17 17 7]

theorem decChar_eq (k : Nat) (fix : List Instr) : decChar k fix = clsBlock k ++ fix ++ accChar := by
  simp [decChar, clsBlock, accChar]

/-- One plain `decChar`: shifts the sextet into x17, ORs the error mask into x6. -/
structure CharStep (c : Byte) (s s' : State) : Prop where
  x17 : s'.x 17 = (s.x 17 <<< 6) ||| (qval c).setWidth 64
  x6 : s'.x 6 = s.x 6 ||| clsErr c
  x : ∀ r : Reg, r ∉ [5, 6, 7, 8, 9, 10, 11, 17] → s'.x r = s.x r
  mem : s'.mem = s.mem
  v : s'.v = s.v

theorem decChar_step (s : State) (k : Nat) : CharStep (chr s k) s (isa.runBlock (decChar k) s) := by
  rw [decChar_eq, Isa.runBlock_append, Isa.runBlock_append]
  obtain ⟨h7, h8⟩ := clsBlock_spec s k
  have hx := clsBlock_x s k; have hm := clsBlock_mem s k; have hv := clsBlock_v s k
  generalize isa.runBlock (clsBlock k) s = s1 at h7 h8 hx hm hv
  have h6 := hx 6 (by decide); have h17 := hx 17 (by decide)
  rw [show isa.runBlock [] s1 = s1 from rfl]
  have n76 : (7 : Reg) ≠ 6 := by decide
  have n717 : (7 : Reg) ≠ 17 := by decide
  have n176 : (17 : Reg) ≠ 6 := by decide
  have n86 : (8 : Reg) ≠ 6 := by decide
  have n817 : (8 : Reg) ≠ 17 := by decide
  have n617 : (6 : Reg) ≠ 17 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [accChar, Isa.runBlock, isa, step, setX_x_self, setX_x_ne _ _ n717, setX_x_ne _ _ n76,
      setX_x_ne _ _ n176, h7, h17]
  · simp only [accChar, Isa.runBlock, isa, step, setX_x_self, setX_x_ne _ _ n617, setX_x_ne _ _ n86, h8, h6]
  · intro r hr
    have : r ≠ 6 ∧ r ≠ 17 := by simp at hr; exact ⟨hr.2.1, hr.2.2.2.2.2.2.2⟩
    simp only [accChar, Isa.runBlock, isa, step, setX_x_ne _ _ this.1, setX_x_ne _ _ this.2]
    apply hx; intro h; apply hr; simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
    rcases h with h | h | h | h | h | h <;> simp [h]
  · rw [mem_block (is := accChar) (by decide) s1, hm]
  · rw [v_block (is := accChar) (by decide) s1, hv]

theorem pack_quad (a b c d : BitVec 6) :
    let g := ((((((0 : BitVec 64) <<< 6 ||| a.setWidth 64) <<< 6) ||| b.setWidth 64) <<< 6 |||
      c.setWidth 64) <<< 6) ||| d.setWidth 64
    leBytes (g >>> 16) 1 ++ leBytes (g >>> 8) 1 ++ leBytes g 1 = bytesOf (a ++ b ++ c ++ d) := by
  simp only [leBytes, List.ofFn_succ, List.ofFn_zero, bytesOf, List.cons_append, List.nil_append,
    List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_⟩ <;> bv_decide

@[simp] theorem leBytes_length {w : Nat} (v : BitVec w) (n : Nat) : (leBytes v n).length = n := by
  simp [leBytes]

@[simp] theorem step_strb_mem (s : State) (t n : Reg) (off : Nat) :
    (step (.strb t n off) s).mem = s.mem.write (s.x n + BitVec.ofNat 64 off) (leBytes (s.x t) 1) := rfl
@[simp] theorem step_strb_x (s : State) (t n : Reg) (off : Nat) : (step (.strb t n off) s).x = s.x := rfl
theorem isa_step (i : Instr) (s : State) : isa.step i s = step i s := rfl
theorem step_lsri (s : State) (d n : Reg) (sh : Nat) : step (.lsri d n sh) s = s.setX d (s.x n >>> sh) := rfl
theorem step_addi (s : State) (d n : Reg) (k : Nat) : step (.addi d n k) s = s.setX d (s.x n + BitVec.ofNat 64 k) := rfl
theorem step_subi (s : State) (d n : Reg) (k : Nat) : step (.subi d n k) s = s.setX d (s.x n - BitVec.ofNat 64 k) := rfl

theorem write3 (m : Mem) (a : BitVec 64) (l0 l1 l2 : List Byte) (h0 : l0.length = 1) (h1 : l1.length = 1)
    (h2 : l2.length = 1) :
    ((m.write a l0).write (a + BitVec.ofNat 64 1) l1).write (a + BitVec.ofNat 64 2) l2 =
      m.write a (l0 ++ l1 ++ l2) := by
  have e1 := Mem.write_append m a l0 l1 (by omega)
  have e2 := Mem.write_append m a (l0 ++ l1) l2 (by simp; omega)
  rw [h0] at e1; simp only [List.length_append, h0, h1] at e2
  rw [e1, e2]

/-- Composition of four plain char steps. -/
theorem chars4 (s s1 s2 s3 s4 : State) (c0 c1 c2 c3 : Byte)
    (h1 : CharStep c0 s s1) (h2 : CharStep c1 s1 s2) (h3 : CharStep c2 s2 s3) (h4 : CharStep c3 s3 s4) :
    s4.x 17 = ((((((s.x 17 <<< 6 ||| (qval c0).setWidth 64) <<< 6) ||| (qval c1).setWidth 64) <<< 6 |||
      (qval c2).setWidth 64) <<< 6) ||| (qval c3).setWidth 64) ∧
    s4.x 6 = s.x 6 ||| clsErr c0 ||| clsErr c1 ||| clsErr c2 ||| clsErr c3 ∧
    (∀ r : Reg, r ∉ [5, 6, 7, 8, 9, 10, 11, 17] → s4.x r = s.x r) ∧ s4.mem = s.mem ∧ s4.v = s.v := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [h4.x17, h3.x17, h2.x17, h1.x17]
  · rw [h4.x6, h3.x6, h2.x6, h1.x6]
  · intro r hr; rw [h4.x r hr, h3.x r hr, h2.x r hr, h1.x r hr]
  · rw [h4.mem, h3.mem, h2.mem, h1.mem]
  · rw [h4.v, h3.v, h2.v, h1.v]

structure ScalarStep (s s' : State) : Prop where
  mem : s'.mem = s.mem.write (s.x 0) (quadBytes (chr s 0) (chr s 1) (chr s 2) (chr s 3))
  x6 : s'.x 6 = s.x 6 ||| clsErr (chr s 0) ||| clsErr (chr s 1) ||| clsErr (chr s 2) ||| clsErr (chr s 3)
  x0 : s'.x 0 = s.x 0 + 3
  x1 : s'.x 1 = s.x 1 + 4
  x2 : s'.x 2 = s.x 2 - 4
  x : ∀ r : Reg, r ∉ [0, 1, 2, 5, 6, 7, 8, 9, 10, 11, 17] → s'.x r = s.x r
  v : s'.v = s.v

def scalarTail : List Instr := storeGroup ++ [addi 0 0 3, addi 1 1 4, subi 2 2 4]

theorem decScalarBody_eq : decScalarBody =
    [movz 17 0] ++ decChar 0 ++ decChar 1 ++ decChar 2 ++ decChar 3 ++ scalarTail := by
  simp [decScalarBody, scalarTail]

theorem scalarTail_mem (t : State) : (isa.runBlock scalarTail t).mem =
    t.mem.write (t.x 0) (leBytes (t.x 17 >>> 16) 1 ++ leBytes (t.x 17 >>> 8) 1 ++ leBytes (t.x 17) 1) := by
  simp only [scalarTail, storeGroup, Isa.runBlock, List.cons_append, List.nil_append, step_strb_mem,
    step_strb_x, isa_step, setX_mem, step_lsri, step_addi, step_subi, setX_x_self,
    setX_x_ne _ _ (by decide : (17 : Reg) ≠ 9), setX_x_ne _ _ (by decide : (0 : Reg) ≠ 9),
    show t.x 0 + BitVec.ofNat 64 0 = t.x 0 by simp]
  rw [write3 _ _ _ _ _ (by simp) (by simp) (by simp)]

theorem not_mem_sub {r : Reg} {a b : List Reg} (h : r ∉ a) (hs : ∀ x ∈ b, x ∈ a) : r ∉ b :=
  fun hb => h (hs r hb)

theorem scalar_dstep (s : State) : ScalarStep s (isa.runBlock decScalarBody s) := by
  rw [decScalarBody_eq]
  repeat rw [Isa.runBlock_append]
  generalize hs0 : isa.runBlock [movz 17 0] s = s0
  have z17 : s0.x 17 = 0 := by rw [← hs0]; simp [Isa.runBlock, isa, step]
  have z1 : s0.x 1 = s.x 1 := by rw [← hs0]; exact x_block 1 (by decide) s
  have z0 : s0.x 0 = s.x 0 := by rw [← hs0]; exact x_block 0 (by decide) s
  have z2 : s0.x 2 = s.x 2 := by rw [← hs0]; exact x_block 2 (by decide) s
  have z6 : s0.x 6 = s.x 6 := by rw [← hs0]; exact x_block 6 (by decide) s
  have zx : ∀ r : Reg, r ≠ 17 → s0.x r = s.x r := fun r hr => by
    rw [← hs0]; simp [Isa.runBlock, isa, step, setX_x_ne _ _ hr]
  have zm : s0.mem = s.mem := by rw [← hs0]; rfl
  have zv : s0.v = s.v := by rw [← hs0]; rfl
  have h1 := decChar_step s0 0
  generalize isa.runBlock (decChar 0) s0 = s1 at h1
  have h2 := decChar_step s1 1
  generalize isa.runBlock (decChar 1) s1 = s2 at h2
  have h3 := decChar_step s2 2
  generalize isa.runBlock (decChar 2) s2 = s3 at h3
  have h4 := decChar_step s3 3
  generalize isa.runBlock (decChar 3) s3 = s4 at h4
  have k1 : ∀ k, chr s1 k = chr s0 k := fun k => by simp only [chr, h1.mem, h1.x 1 (by decide)]
  have k2 : ∀ k, chr s2 k = chr s0 k := fun k => by simp only [chr, h2.mem, h2.x 1 (by decide), ← k1]
  have k3 : ∀ k, chr s3 k = chr s0 k := fun k => by simp only [chr, h3.mem, h3.x 1 (by decide), ← k2]
  have k0 : ∀ k, chr s0 k = chr s k := fun k => by simp only [chr, zm, z1]
  rw [k1, k0] at h2; rw [k2, k0] at h3; rw [k3, k0] at h4; rw [k0] at h1
  obtain ⟨e17, e6, ex, em, ev⟩ := chars4 _ _ _ _ _ _ _ _ _ h1 h2 h3 h4
  rw [z17, z6] at *
  have n9 : (9 : Reg) ≠ 17 := by decide
  have f0 : s4.x 0 = s.x 0 := by rw [ex 0 (by decide), z0]
  have f1 : s4.x 1 = s.x 1 := by rw [ex 1 (by decide), z1]
  have f2 : s4.x 2 = s.x 2 := by rw [ex 2 (by decide), z2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hst : (isa.runBlock scalarTail s4).mem =
        s4.mem.write (s4.x 0) (leBytes (s4.x 17 >>> 16) 1 ++ leBytes (s4.x 17 >>> 8) 1 ++ leBytes (s4.x 17) 1) := by
      exact scalarTail_mem s4
    rw [hst, f0, em, zm, e17]
    congr 1
    exact pack_quad _ _ _ _
  · rw [x_block 6 (is := scalarTail) (by decide) s4, e6]
  · simp only [scalarTail, storeGroup, Isa.runBlock, isa, step, List.cons_append, List.nil_append, setX_x_self,
      setX_x_ne _ _ (by decide : (0 : Reg) ≠ 9), setX_x_ne _ _ (by decide : (0 : Reg) ≠ 2),
      setX_x_ne _ _ (by decide : (0 : Reg) ≠ 1), f0]; rfl
  · simp only [scalarTail, storeGroup, Isa.runBlock, isa, step, List.cons_append, List.nil_append, setX_x_self,
      setX_x_ne _ _ (by decide : (1 : Reg) ≠ 9), setX_x_ne _ _ (by decide : (1 : Reg) ≠ 2),
      setX_x_ne _ _ (by decide : (1 : Reg) ≠ 0), f1]; rfl
  · simp only [scalarTail, storeGroup, Isa.runBlock, isa, step, List.cons_append, List.nil_append, setX_x_self,
      setX_x_ne _ _ (by decide : (2 : Reg) ≠ 9), setX_x_ne _ _ (by decide : (2 : Reg) ≠ 1),
      setX_x_ne _ _ (by decide : (2 : Reg) ≠ 0), f2]; rfl
  · intro r hr
    rw [x_block_set [9, 0, 1, 2] (is := scalarTail) (by decide) s4 r
      (not_mem_sub (b := [9, 0, 1, 2]) hr (by decide))]
    rw [ex r (not_mem_sub (b := [5, 6, 7, 8, 9, 10, 11, 17]) hr (by decide)),
      zx r (fun h => hr (by simp [h]))]
  · rw [v_block (is := scalarTail) (by decide) s4, ev, zv]

end VB64.Arm
