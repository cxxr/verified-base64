import VB64.Arm32.EncodeMain
import VB64.DecodeShared

/-! # ARMv7 decode: block lemmas -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

set_option linter.unusedSectionVars false

namespace VB64.Arm32

variable [A : Alphabet]
open Instr

/-! ## Lane lemmas -/

def dT (j : Nat) : D := tableReg decTable j

/-- The sextet (or 0xFF) `decLook` produces for a char. -/
def laneVal (c : Byte) : Byte :=
  tbl32 (dT 8) (dT 9) (dT 10) (dT 11) (c - 43 - 32 - 32)
    (tbl32 (dT 4) (dT 5) (dT 6) (dT 7) (c - 43 - 32) (tbl32 (dT 0) (dT 1) (dT 2) (dT 3) (c - 43) 255))

theorem laneVal_ok : ∀ c : Byte, qok c = true → laneVal c = (qval c).setWidth 8 := by decide_alphabet
theorem laneVal_bad : ∀ c : Byte, qok c = false → laneVal c = 255 := by decide_alphabet
theorem laneVal_msb : ∀ c : Byte, (laneVal c).msb = !qok c := by decide_alphabet
theorem laneVal_A : laneVal 65 = 0 := by decide_alphabet

/-- The three bytes the code produces from four chars. -/
def quadOut (c0 c1 c2 c3 : Byte) : List Byte :=
  [ (laneVal c0 <<< 2) ||| (laneVal c1 >>> 4),
    (laneVal c1 <<< 4) ||| (laneVal c2 >>> 2),
    (laneVal c2 <<< 6) ||| laneVal c3 ]

theorem quadOut_ok (c0 c1 c2 c3 : Byte) (h0 : qok c0 = true) (h1 : qok c1 = true) (h2 : qok c2 = true)
    (h3 : qok c3 = true) : quadOut c0 c1 c2 c3 = quadBytes c0 c1 c2 c3 := by
  rw [quadOut, laneVal_ok _ h0, laneVal_ok _ h1, laneVal_ok _ h2, laneVal_ok _ h3,
    VB64.pack0 _ _ _ (qval c3), VB64.pack1 (qval c0), VB64.pack2 (qval c0) (qval c1)]
  rfl

/-! ## Raw block effects -/

/-- Registers holding constants across the decode loops. -/
structure DecRegs (s : State) : Prop where
  t0 : s.d 16 = dT 0
  t1 : s.d 17 = dT 1
  t2 : s.d 18 = dT 2
  t3 : s.d 19 = dT 3
  t4 : s.d 20 = dT 4
  t5 : s.d 21 = dT 5
  t6 : s.d 22 = dT 6
  t7 : s.d 23 = dT 7
  t8 : s.d 24 = dT 8
  t9 : s.d 25 = dT 9
  t10 : s.d 26 = dT 10
  t11 : s.d 27 = dT 11
  k43 : s.d 28 = fun _ => 43
  k32 : s.d 29 = fun _ => 32

def lookRaw (t : State) (c : Byte) (i : Fin 8) : Byte :=
  tbl32 (t.d 24) (t.d 25) (t.d 26) (t.d 27) (c - t.d 28 i - t.d 29 i - t.d 29 i)
    (tbl32 (t.d 20) (t.d 21) (t.d 22) (t.d 23) (c - t.d 28 i - t.d 29 i)
      (tbl32 (t.d 16) (t.d 17) (t.d 18) (t.d 19) (c - t.d 28 i) 255))

theorem lookRaw_eq (t : State) (hR : DecRegs t) (c : Byte) (i : Fin 8) : lookRaw t c i = laneVal c := by
  unfold lookRaw
  rw [hR.t0, hR.t1, hR.t2, hR.t3, hR.t4, hR.t5, hR.t6, hR.t7, hR.t8, hR.t9, hR.t10, hR.t11, hR.k43, hR.k32]
  rfl

def lk (c o : DReg) : List Instr := decLook c o ++ [vorr 30 30 o]

theorem decCompute_eq : decCompute = lk 0 4 ++ lk 1 5 ++ lk 2 6 ++ lk 3 7 ++ decPack := rfl

macro "lsimp" : tactic => `(tactic|
  simp [Isa.runBlock, isa, step, ldN, ldL, stN, stL, State.setR, State.setD, State.setDs, dAdd,
    List.ofFn_succ, at32, lane, decLook, lookRaw, lk, decPack])


section
variable (t : State)

theorem lk0_o : (isa.runBlock (lk 0 4) t).d 4 = fun i => lookRaw t (t.d 0 i) i := by funext i; lsimp
theorem lk1_o : (isa.runBlock (lk 1 5) t).d 5 = fun i => lookRaw t (t.d 1 i) i := by funext i; lsimp
theorem lk2_o : (isa.runBlock (lk 2 6) t).d 6 = fun i => lookRaw t (t.d 2 i) i := by funext i; lsimp
theorem lk3_o : (isa.runBlock (lk 3 7) t).d 7 = fun i => lookRaw t (t.d 3 i) i := by funext i; lsimp
theorem lk0_e : (isa.runBlock (lk 0 4) t).d 30 = fun i => t.d 30 i ||| lookRaw t (t.d 0 i) i := by
  funext i; lsimp
theorem lk1_e : (isa.runBlock (lk 1 5) t).d 30 = fun i => t.d 30 i ||| lookRaw t (t.d 1 i) i := by
  funext i; lsimp
theorem lk2_e : (isa.runBlock (lk 2 6) t).d 30 = fun i => t.d 30 i ||| lookRaw t (t.d 2 i) i := by
  funext i; lsimp
theorem lk3_e : (isa.runBlock (lk 3 7) t).d 30 = fun i => t.d 30 i ||| lookRaw t (t.d 3 i) i := by
  funext i; lsimp

theorem pack_d4 : (isa.runBlock decPack t).d 4 = fun i => (t.d 4 i <<< 2) ||| (t.d 5 i >>> 4) := by
  funext i; lsimp
theorem pack_d5 : (isa.runBlock decPack t).d 5 = fun i => (t.d 5 i <<< 4) ||| (t.d 6 i >>> 2) := by
  funext i; lsimp
theorem pack_d6 : (isa.runBlock decPack t).d 6 = fun i => (t.d 6 i <<< 6) ||| t.d 7 i := by
  funext i; lsimp
end

theorem lk_d' (c o : DReg) (t : State) (r : DReg) (hr : r ≠ o ∧ r ≠ 30 ∧ r ≠ 31) :
    (isa.runBlock (lk c o) t).d r = t.d r := by
  apply d_block_set [o, 30, 31] _ t r (by simp; exact hr)
  simp [lk, decLook, writesDIn, writesD, dAdd]

theorem lk_r (c o : DReg) (t : State) : (isa.runBlock (lk c o) t).r = t.r :=
  rs_block (by simp [lk, decLook, noR, writesR]) t
theorem lk_mem (c o : DReg) (t : State) : (isa.runBlock (lk c o) t).mem = t.mem :=
  mem_block (by simp [lk, decLook, noStore]) t

theorem decRegs_of {s s' : State} (h : ∀ r : DReg, 16 ≤ r.val → r.val ≤ 29 → s'.d r = s.d r)
    (hR : DecRegs s) : DecRegs s' :=
  { t0 := by rw [h 16 (by decide) (by decide), hR.t0]
    t1 := by rw [h 17 (by decide) (by decide), hR.t1]
    t2 := by rw [h 18 (by decide) (by decide), hR.t2]
    t3 := by rw [h 19 (by decide) (by decide), hR.t3]
    t4 := by rw [h 20 (by decide) (by decide), hR.t4]
    t5 := by rw [h 21 (by decide) (by decide), hR.t5]
    t6 := by rw [h 22 (by decide) (by decide), hR.t6]
    t7 := by rw [h 23 (by decide) (by decide), hR.t7]
    t8 := by rw [h 24 (by decide) (by decide), hR.t8]
    t9 := by rw [h 25 (by decide) (by decide), hR.t9]
    t10 := by rw [h 26 (by decide) (by decide), hR.t10]
    t11 := by rw [h 27 (by decide) (by decide), hR.t11]
    k43 := by rw [h 28 (by decide) (by decide), hR.k43]
    k32 := by rw [h 29 (by decide) (by decide), hR.k32] }

theorem not_mem_hi (r : DReg) (h1 : 16 ≤ r.val) (h2 : r.val ≤ 29) (l : List DReg)
    (hl : ∀ x ∈ l, x.val < 16 ∨ 29 < x.val := by decide) : r ∉ l := by
  intro h; have := hl r h; omega

theorem hi_ne (r : DReg) (h1 : 16 ≤ r.val) (h2 : r.val ≤ 29) (o : DReg) (ho : o.val < 16 := by decide) :
    r ≠ o ∧ r ≠ 30 ∧ r ≠ 31 := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · subst h; omega
  · subst h; revert h2; decide
  · subst h; revert h2; decide

/-! ## The compute block, lane by lane -/

/-- What `decCompute` does to one lane. -/
structure LaneC (c0 c1 c2 c3 : Byte) (e : Byte) (t' : State) (i : Fin 8) : Prop where
  o4 : t'.d 4 i = (laneVal c0 <<< 2) ||| (laneVal c1 >>> 4)
  o5 : t'.d 5 i = (laneVal c1 <<< 4) ||| (laneVal c2 >>> 2)
  o6 : t'.d 6 i = (laneVal c2 <<< 6) ||| laneVal c3
  err : t'.d 30 i = e ||| laneVal c0 ||| laneVal c1 ||| laneVal c2 ||| laneVal c3

theorem decC_lane (t : State) (hR : DecRegs t) (i : Fin 8) :
    LaneC (t.d 0 i) (t.d 1 i) (t.d 2 i) (t.d 3 i) (t.d 30 i) (isa.runBlock decCompute t) i := by
  rw [decCompute_eq]
  repeat rw [Isa.runBlock_append]
  generalize hs1 : isa.runBlock (lk 0 4) t = s1
  have a4 := lk0_o t; have a30 := lk0_e t
  have ad := lk_d' 0 4 t
  rw [hs1] at a4 a30 ad
  have hR1 : DecRegs s1 := decRegs_of (fun r h1 h2 => ad r (hi_ne r h1 h2 4)) hR
  generalize hs2 : isa.runBlock (lk 1 5) s1 = s2
  have b5 := lk1_o s1; have b30 := lk1_e s1
  have bd := lk_d' 1 5 s1
  rw [hs2] at b5 b30 bd
  have hR2 : DecRegs s2 := decRegs_of (fun r h1 h2 => bd r (hi_ne r h1 h2 5)) hR1
  generalize hs3 : isa.runBlock (lk 2 6) s2 = s3
  have c6 := lk2_o s2; have c30 := lk2_e s2
  have cd := lk_d' 2 6 s2
  rw [hs3] at c6 c30 cd
  have hR3 : DecRegs s3 := decRegs_of (fun r h1 h2 => cd r (hi_ne r h1 h2 6)) hR2
  generalize hs4 : isa.runBlock (lk 3 7) s3 = s4
  have d7 := lk3_o s3; have d30 := lk3_e s3
  have dd := lk_d' 3 7 s3
  rw [hs4] at d7 d30 dd
  have p4 := pack_d4 s4; have p5 := pack_d5 s4; have p6 := pack_d6 s4
  have pd : (isa.runBlock decPack s4).d 30 = s4.d 30 := d_block_set [4, 5, 6, 31] (by decide) s4 30 (by decide)
  -- the lane values
  have v0 : s4.d 4 i = laneVal (t.d 0 i) := by
    rw [dd 4 (by decide), cd 4 (by decide), bd 4 (by decide), a4]; exact lookRaw_eq t hR _ _
  have v1 : s4.d 5 i = laneVal (t.d 1 i) := by
    rw [dd 5 (by decide), cd 5 (by decide), b5]; simp only [lookRaw_eq s1 hR1, ad 1 (by decide)]
  have v2 : s4.d 6 i = laneVal (t.d 2 i) := by
    rw [dd 6 (by decide), c6]; simp only [lookRaw_eq s2 hR2, bd 2 (by decide), ad 2 (by decide)]
  have v3 : s4.d 7 i = laneVal (t.d 3 i) := by
    rw [d7]; simp only [lookRaw_eq s3 hR3, cd 3 (by decide), bd 3 (by decide), ad 3 (by decide)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [p4]; simp only [v0, v1]
  · rw [p5]; simp only [v1, v2]
  · rw [p6]; simp only [v2, v3]
  · rw [pd]
    simp only [d30, c30, b30, a30, lookRaw_eq s3 hR3, lookRaw_eq s2 hR2, lookRaw_eq s1 hR1, lookRaw_eq t hR,
      cd 3 (by decide), bd 3 (by decide), ad 3 (by decide), bd 2 (by decide), ad 2 (by decide),
      ad 1 (by decide)]

def decCWs : List DReg := [4, 5, 6, 7, 30, 31]

theorem decC_d (t : State) (r : DReg) (hr : r ∉ decCWs) : (isa.runBlock decCompute t).d r = t.d r :=
  d_block_set decCWs (by decide) t r hr
theorem decC_r (t : State) : (isa.runBlock decCompute t).r = t.r := rs_block (by decide) t
theorem decC_mem (t : State) : (isa.runBlock decCompute t).mem = t.mem := mem_block (by decide) t

/-! ## The NEON block -/

/-- Char `k` of the block at `r1`. -/
abbrev mc (s : State) (k : Nat) : Byte := s.mem (s.r 1 + BitVec.ofNat 32 k)

/-- The 24 bytes a NEON block stores for 32 chars. -/
def neonOut (m : Mem32) (a : BitVec 32) : List Byte :=
  List.ofFn (n := 24) fun p =>
    let c (k : Nat) := m (a + BitVec.ofNat 32 (4 * (p.val / 3) + k))
    (quadOut (c 0) (c 1) (c 2) (c 3)).getD (p.val % 3) 0

theorem decNeonBody_split : decNeonBody = [vld 4 0 1] ++ decCompute ++ [vst 3 4 0, subi 2 2 32] := rfl

/-- What the NEON block does. -/
structure NeonStep (s s' : State) : Prop where
  mem : s'.mem = s.mem.write (s.r 0) (neonOut s.mem (s.r 1))
  r0 : s'.r 0 = s.r 0 + 24
  r1 : s'.r 1 = s.r 1 + 32
  r2 : s'.r 2 = s.r 2 - 32
  r : ∀ r : CReg, r ≠ 0 → r ≠ 1 → r ≠ 2 → s'.r r = s.r r
  hi : ∀ r : DReg, 16 ≤ r.val → r.val ≤ 29 → s'.d r = s.d r
  err : ∀ i : Fin 8, (s'.d 30 i).msb = ((s.d 30 i).msb || !qok (mc s (4 * i.val)) ||
    !qok (mc s (4 * i.val + 1)) || !qok (mc s (4 * i.val + 2)) || !qok (mc s (4 * i.val + 3)))

theorem neon_dstep (s : State) (hR : DecRegs s) : NeonStep s (isa.runBlock decNeonBody s) := by
  rw [decNeonBody_split, Isa.runBlock_append, Isa.runBlock_append]
  generalize hs1 : isa.runBlock [vld 4 0 1] s = s1
  have m1 : s1.mem = s.mem := by rw [← hs1]; exact mem_block (by decide) s
  have r0 : s1.r 0 = s.r 0 := by rw [← hs1]; exact r_block 0 (by decide) s
  have r1 : s1.r 1 = s.r 1 + 32 := by rw [← hs1]; lsimp
  have rr : ∀ r : CReg, r ≠ 1 → s1.r r = s.r r := fun r h => by
    rw [← hs1]; exact r_block r (by simp [keepsR, writesR, h]) s
  have hi1 : ∀ r : DReg, 4 ≤ r.val → s1.d r = s.d r := fun r h => by
    rw [← hs1]; apply d_block_set [0, 1, 2, 3] (by decide) s r
    intro hm; simp at hm; rcases hm with rfl | rfl | rfl | rfl <;> revert h <;> decide
  have dk0 : ∀ i : Fin 8, s1.d 0 i = mc s (4 * i.val) := fun i => by rw [← hs1]; lsimp
  have dk1 : ∀ i : Fin 8, s1.d 1 i = mc s (4 * i.val + 1) := fun i => by rw [← hs1]; lsimp
  have dk2 : ∀ i : Fin 8, s1.d 2 i = mc s (4 * i.val + 2) := fun i => by rw [← hs1]; lsimp
  have dk3 : ∀ i : Fin 8, s1.d 3 i = mc s (4 * i.val + 3) := fun i => by rw [← hs1]; lsimp
  have d30 : s1.d 30 = s.d 30 := hi1 30 (by decide)
  have hR1 : DecRegs s1 := decRegs_of (fun r h _ => hi1 r (by omega)) hR
  have hl := decC_lane s1 hR1
  have hd := decC_d s1; have hr := decC_r s1; have hm := decC_mem s1
  generalize isa.runBlock decCompute s1 = s2 at hl hd hr hm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Isa.runBlock, isa, step, stN, State.setR, setR_mem]
    rw [hm, m1, hr, r0]
    congr 1
    apply List.ext_getElem (by simp [neonOut])
    intro p h1 h2
    simp only [List.getElem_ofFn, neonOut]
    have hp : p % 3 < 3 := Nat.mod_lt _ (by omega)
    have e2 : p / 3 % 8 = p / 3 := Nat.mod_eq_of_lt (by simp at h1; omega)
    have L := hl ⟨p / 3 % 8, Nat.mod_lt _ (by decide)⟩
    simp only [e2] at L
    rw [dk0, dk1, dk2, dk3] at L
    simp only [mc, Nat.add_zero]
    generalize hk : p % 3 = k at hp
    obtain _ | _ | _ | k := k
    · simp only [dAdd, show (4 : DReg) + Fin.ofNat 32 0 = 4 from rfl, e2, L.o4, quadOut]; rfl
    · simp only [dAdd, show (4 : DReg) + Fin.ofNat 32 1 = 5 from rfl, e2, L.o5, quadOut]; rfl
    · simp only [dAdd, show (4 : DReg) + Fin.ofNat 32 2 = 6 from rfl, e2, L.o6, quadOut]; rfl
    · omega
  · simp [Isa.runBlock, isa, step, stN, State.setR, hr, r0, at32]
  · simp [Isa.runBlock, isa, step, stN, State.setR, hr, r1]
  · simp [Isa.runBlock, isa, step, stN, State.setR, hr, rr 2 (by decide)]
  · intro r a b c
    rw [r_block r (is := [vst 3 4 0, subi 2 2 32]) (by simp [keepsR, writesR, a, c]) s2, hr,
      rr r b]
  · intro r a b
    rw [d_block_set [] (is := [vst 3 4 0, subi 2 2 32]) (by decide) s2 r (by simp),
      hd r (by intro h; simp [decCWs] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> revert a b <;> decide),
      hi1 r (by omega)]
  · intro i
    rw [d_block_set [] (is := [vst 3 4 0, subi 2 2 32]) (by decide) s2 30 (by simp), (hl i).err,
      d30]
    rw [dk0, dk1, dk2, dk3]
    simp only [BitVec.msb_or, laneVal_msb]

theorem neonOut_spec (m : Mem32) (a : BitVec 32) (h : (m.read a 32).all qok = true) :
    neonOut m a = VB64.decodeBody (m.read a 32) := by
  apply eq_decodeBody_of _ _ 8 (by simp) (by simp [neonOut])
  intro i hi j hj hp
  have hc : ∀ k < 4, qok (m (a + BitVec.ofNat 32 (4 * i + k))) = true := by
    intro k hk
    have := List.all_eq_true.mp h _ (List.getElem_mem (l := m.read a 32) (n := 4 * i + k) (by simp; omega))
    rwa [Mem32.read_getElem] at this
  simp only [neonOut, List.getElem_ofFn, dgrp,
    Mem32.read_getD _ _ 32 _ (by omega : 4 * i < 32), Mem32.read_getD _ _ 32 _ (by omega : 4 * i + 1 < 32),
    Mem32.read_getD _ _ 32 _ (by omega : 4 * i + 2 < 32), Mem32.read_getD _ _ 32 _ (by omega : 4 * i + 3 < 32)]
  have e1 : (3 * i + j) / 3 = i := by omega
  have e2 : (3 * i + j) % 3 = j := by omega
  simp only [e1, e2, Nat.add_zero]
  rw [quadOut_ok _ _ _ _ (by simpa using hc 0 (by omega)) (hc 1 (by omega)) (hc 2 (by omega)) (hc 3 (by omega))]

/-! ## The single-lane block -/

/-- Lanes 1..7 of the char registers hold `A`. -/
def LanesA (s : State) : Prop :=
  ∀ i : Fin 8, i.val ≠ 0 → s.d 0 i = 65 ∧ s.d 1 i = 65 ∧ s.d 2 i = 65 ∧ s.d 3 i = 65

theorem decLaneBody_split : decLaneBody = [vldl 4 0 1] ++ decCompute ++ [vstl 3 4 0, subi 2 2 4] := rfl

structure LaneStep (s s' : State) : Prop where
  mem : s'.mem = s.mem.write (s.r 0) (quadOut (mc s 0) (mc s 1) (mc s 2) (mc s 3))
  r0 : s'.r 0 = s.r 0 + 3
  r1 : s'.r 1 = s.r 1 + 4
  r2 : s'.r 2 = s.r 2 - 4
  r : ∀ r : CReg, r ≠ 0 → r ≠ 1 → r ≠ 2 → s'.r r = s.r r
  hi : ∀ r : DReg, 16 ≤ r.val → r.val ≤ 29 → s'.d r = s.d r
  lanes : LanesA s'
  err0 : (s'.d 30 0).msb = ((s.d 30 0).msb || !qok (mc s 0) || !qok (mc s 1) || !qok (mc s 2) ||
    !qok (mc s 3))
  errN : ∀ i : Fin 8, i.val ≠ 0 → s'.d 30 i = s.d 30 i

theorem stL3_list (t : State) :
    List.ofFn (n := 3) (fun j => t.d (dAdd 4 j.val) 0) = [t.d 4 0, t.d 5 0, t.d 6 0] := by
  simp only [List.ofFn_succ, List.ofFn_zero]; rfl

theorem lane_dstep (s : State) (hR : DecRegs s) (hA : LanesA s) : LaneStep s (isa.runBlock decLaneBody s) := by
  rw [decLaneBody_split, Isa.runBlock_append, Isa.runBlock_append]
  generalize hs1 : isa.runBlock [vldl 4 0 1] s = s1
  have m1 : s1.mem = s.mem := by rw [← hs1]; exact mem_block (by decide) s
  have r0 : s1.r 0 = s.r 0 := by rw [← hs1]; exact r_block 0 (by decide) s
  have r1 : s1.r 1 = s.r 1 + 4 := by rw [← hs1]; lsimp
  have rr : ∀ r : CReg, r ≠ 1 → s1.r r = s.r r := fun r h => by
    rw [← hs1]; exact r_block r (by simp [keepsR, writesR, h]) s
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
    have : (i = 0) = False := by simp [Fin.ext_iff, hi]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> lsimp <;> intro h <;> exact absurd (congrArg Fin.val h) hi
  have d30 : s1.d 30 = s.d 30 := hi1 30 (by decide)
  have hR1 : DecRegs s1 := decRegs_of (fun r h _ => hi1 r (by omega)) hR
  have hl := decC_lane s1 hR1
  have hd := decC_d s1; have hr := decC_r s1; have hm := decC_mem s1
  generalize isa.runBlock decCompute s1 = s2 at hl hd hr hm
  have post_d : ∀ r, (isa.runBlock [vstl 3 4 0, subi 2 2 4] s2).d r = s2.d r := fun r =>
    d_block_set [] (by decide) s2 r (by simp)
  have lo : ∀ r : DReg, r.val < 4 → s2.d r = s1.d r := fun r h => hd r (by
    intro hm; simp [decCWs] at hm; rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> revert h <;> decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Isa.runBlock, isa, step, stL, State.setR, setR_mem]
    rw [stL3_list, hm, m1, hr, r0, (hl 0).o4, (hl 0).o5, (hl 0).o6, dk0, dk1, dk2, dk3]; rfl
  · simp [Isa.runBlock, isa, step, stL, State.setR, hr, r0, at32]
  · simp [Isa.runBlock, isa, step, stL, State.setR, hr, r1]
  · simp [Isa.runBlock, isa, step, stL, State.setR, hr, rr 2 (by decide)]
  · intro r a b c
    rw [r_block r (is := [vstl 3 4 0, subi 2 2 4]) (by simp [keepsR, writesR, a, c]) s2, hr, rr r b]
  · intro r a b
    rw [post_d, hd r (by intro h; simp [decCWs] at h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> revert a b <;> decide),
      hi1 r (by omega)]
  · intro i hi
    obtain ⟨e0, e1, e2, e3⟩ := dkN i hi
    obtain ⟨a0, a1, a2, a3⟩ := hA i hi
    simp only [post_d]
    rw [lo 0 (by decide), lo 1 (by decide), lo 2 (by decide), lo 3 (by decide), e0, e1, e2, e3]
    exact ⟨a0, a1, a2, a3⟩
  · rw [post_d, (hl 0).err, d30, dk0, dk1, dk2, dk3]
    simp only [BitVec.msb_or, laneVal_msb]
  · intro i hi
    obtain ⟨e0, e1, e2, e3⟩ := dkN i hi
    obtain ⟨a0, a1, a2, a3⟩ := hA i hi
    rw [post_d, (hl i).err, d30, e0, e1, e2, e3, a0, a1, a2, a3, laneVal_A]
    simp

end VB64.Arm32
