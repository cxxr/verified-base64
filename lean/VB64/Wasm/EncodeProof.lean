import VB64.Wasm.Lemmas

/-! # WebAssembly encode: functional correctness -/

set_option linter.all false

namespace VB64.Wasm
open Instr
open Arm32 (toNat_add_of_lt32 ofNat_add_ofNat32 ofNat_sub_ofNat32)
open Arm32.Mem32 (read_length read_getD read_write_disjoint read_sub write_append write_nil)

variable [A : Alphabet]

/-! ## The vector core -/

/-- The sextets that the first half of `encCore` leaves in v1. -/
def encSx (v : V) : V :=
  let w := swizzleV v (vecOf encShuf)
  lane (· ||| ·) (lane (· ||| ·) (lane (· ||| ·)
    (lane (· &&& ·) (ofW32 fun j => w32 w j >>> 18) (vecOf (dwords 0x3f)))
    (lane (· &&& ·) (ofW32 fun j => w32 w j >>> 4) (vecOf (dwords 0x3f00))))
    (lane (· &&& ·) (ofW32 fun j => w32 w j <<< 10) (vecOf (dwords 0x3f0000))))
    (lane (· &&& ·) (ofW32 fun j => w32 w j <<< 24) (vecOf (dwords 0x3f000000)))

def sexByte (v : V) (k : Fin 16) : Byte :=
  ((v ⟨3 * (k.val / 4), by omega⟩ ++ v ⟨3 * (k.val / 4) + 1, by omega⟩ ++ v ⟨3 * (k.val / 4) + 2, by omega⟩).extractLsb'
    (18 - 6 * (k.val % 4)) 6).setWidth 8

set_option maxHeartbeats 2000000 in
theorem encSx_lane (v : V) (k : Fin 16) : encSx v k = sexByte v k := by
  obtain ⟨n, hn⟩ := k
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n
  all_goals first
    | omega
    | (simp only [encSx, sexByte, lane, ofW32, w32, swizzleV, vecOf_dwords]
       simp (config := {decide := true}) [vecOf, encShuf, bytes16, List.getD_cons_succ, List.getD_cons_zero]
       bv_decide)

/-- What the second half does to each lane. -/
def encMapB (a : Byte) : Byte :=
  a + swizzleV (vecOf encLut) (fun _ => (if (51 : Byte) ≤ a then a - 51 else 0) |||
    ((if a.slt 26 then 0xFF else 0) &&& 13)) 0

theorem encMapB_enc6 : ∀ v : BitVec 6, encMapB (v.setWidth 8) = enc6 v := by decide_alphabet

structure EncRegs (s : State) : Prop where
  c6 : s.v 6 = vecOf encShuf
  c7 : s.v 7 = vecOf (dwords 0x3f)
  c8 : s.v 8 = vecOf (dwords 0x3f00)
  c9 : s.v 9 = vecOf (dwords 0x3f0000)
  c10 : s.v 10 = vecOf (dwords 0x3f000000)
  c11 : s.v 11 = vecOf (splat 51)
  c12 : s.v 12 = vecOf (splat 26)
  c13 : s.v 13 = vecOf (splat 13)
  c14 : s.v 14 = vecOf encLut

theorem encRegs_of {s s' : State} (h : ∀ k : VReg, 6 ≤ k.val → s'.v k = s.v k) (hR : EncRegs s) : EncRegs s' :=
  { c6 := by rw [h 6 (by decide), hR.c6]
    c7 := by rw [h 7 (by decide), hR.c7]
    c8 := by rw [h 8 (by decide), hR.c8]
    c9 := by rw [h 9 (by decide), hR.c9]
    c10 := by rw [h 10 (by decide), hR.c10]
    c11 := by rw [h 11 (by decide), hR.c11]
    c12 := by rw [h 12 (by decide), hR.c12]
    c13 := by rw [h 13 (by decide), hR.c13]
    c14 := by rw [h 14 (by decide), hR.c14] }

def encSxOps : List Instr := encCore.take 12
def encMapOps : List Instr := encCore.drop 12
theorem encCore_split : encCore = encSxOps ++ encMapOps := rfl

theorem encSxOps_v1 (s : State) (hR : EncRegs s) : (isa.runBlock encSxOps s).v 1 = encSx (s.v 0) := by
  simp only [encSxOps, encCore, List.take]; run
  simp only [hR.c6, hR.c7, hR.c8, hR.c9, hR.c10]; rfl

theorem encMapOps_v1 (s : State) (hR : EncRegs s) :
    (isa.runBlock encMapOps s).v 1 = fun k => encMapB (s.v 1 k) := by
  simp only [encMapOps, encCore, List.drop]; run
  simp only [hR.c11, hR.c12, hR.c13, hR.c14]
  funext k
  simp only [lane, encMapB, swizzleV, vecOf_splat]
  rfl

theorem not_low {k : VReg} (hk : 6 ≤ k.val) : k ∉ [0, 1, 2, 3, 4, 5] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> revert hk <;> decide

theorem encCore_v1 (s : State) (hR : EncRegs s) :
    (isa.runBlock encCore s).v 1 = fun k => encMapB (encSx (s.v 0) k) := by
  rw [encCore_split, Isa.runBlock_append]
  have hR' := encRegs_of (fun k hk => v_block [0, 1, 2, 3, 4, 5] (is := encSxOps) (by decide) s k (not_low hk)) hR
  rw [encMapOps_v1 _ hR', encSxOps_v1 s hR]

theorem encCore_grp (v : V) (i j : Nat) (hi : i < 4) (hj : j < 4) :
    encMapB (encSx v ⟨4 * i + j, by omega⟩) =
      (encodeGroup (v ⟨3 * i, by omega⟩) (v ⟨3 * i + 1, by omega⟩) (v ⟨3 * i + 2, by omega⟩)).getD j 0 := by
  rw [encSx_lane]
  have e1 : (4 * i + j) / 4 = i := by omega
  have e2 : (4 * i + j) % 4 = j := by omega
  simp only [sexByte, e1, e2]
  generalize v ⟨3 * i, by omega⟩ = x
  generalize v ⟨3 * i + 1, by omega⟩ = y
  generalize v ⟨3 * i + 2, by omega⟩ = z
  obtain _ | _ | _ | _ | j := j
  · rw [encMapB_enc6]; simp [encodeGroup, sextets, group]
  · rw [encMapB_enc6]; simp [encodeGroup, sextets, group]
  · rw [encMapB_enc6]; simp [encodeGroup, sextets, group]
  · rw [encMapB_enc6]; simp [encodeGroup, sextets, group]
  · omega

/-! ## Block summaries -/

/-- Everything a block keeps besides the cursors: the original dst and the constants. -/
structure Kept (s s' : State) : Prop where
  r3 : s'.r 3 = s.r 3
  v : ∀ k : VReg, 6 ≤ k.val → s'.v k = s.v k

theorem kept_block {is : List Instr} (hr : is.all (rIn [0, 1, 2, 4, 5]) = true)
    (hv : is.all (vIn [0, 1, 2, 3, 4, 5]) = true) (s : State) : Kept s (isa.runBlock is s) :=
  ⟨r_block _ hr s 3 (by decide), fun k hk => v_block _ hv s k (not_low hk)⟩

/-- What every encode loop body does, in terms of a chunk of `c` input bytes. -/
structure EncStep (c : Nat) (s s' : State) : Prop where
  mem : s'.mem = s.mem.write (s.r 0) (VB64.encode (s.mem.read (s.r 1) c))
  r0 : s'.r 0 = s.r 0 + BitVec.ofNat 32 (c / 3 * 4)
  r1 : s'.r 1 = s.r 1 + BitVec.ofNat 32 c
  r2 : s'.r 2 = s.r 2 - BitVec.ofNat 32 c
  kept : Kept s s'

/-- The tails write one final group and leave r1, r2 alone. -/
structure TailStep (pad : Bool) (c : Nat) (s s' : State) : Prop where
  mem : s'.mem = s.mem.write (s.r 0) (enc pad (s.mem.read (s.r 1) c))
  r0 : s'.r 0 = s.r 0 + BitVec.ofNat 32 (encCap pad c)
  kept : Kept s s'

theorem core_r (s : State) (r : Reg) : (isa.runBlock encCore s).r r = s.r r :=
  r_block [] (by decide) s r (by simp)
theorem core_mem (s : State) : (isa.runBlock encCore s).mem = s.mem := mem_block (by decide) s

def vecFin : List Instr := [ vstore 0 0 1, addi 1 1 12, addi 0 0 16, subi 2 2 12 ]
theorem encVecBody_split : encVecBody = [ vload 0 1 0 ] ++ encCore ++ vecFin := rfl

theorem vec_step (s : State) (hR : EncRegs s) : EncStep 12 s (isa.runBlock encVecBody s) := by
  have hk : Kept s (isa.runBlock encVecBody s) := kept_block (by decide) (by decide) s
  rw [encVecBody_split, Isa.runBlock_append, Isa.runBlock_append] at hk ⊢
  have l0 : (isa.runBlock [vload 0 1 0] s).v 0 = loadV s.mem (s.r 1) := by run; simp
  have lm : (isa.runBlock [vload 0 1 0] s).mem = s.mem := mem_block (by decide) s
  have lr := fun r => r_block [] (is := [vload 0 1 0]) (by decide) s r (by simp)
  have hR1 := encRegs_of (kept_block (is := [vload 0 1 0]) (by decide) (by decide) s).v hR
  generalize isa.runBlock [vload 0 1 0] s = s1 at l0 lm lr hR1 hk ⊢
  have c1 := encCore_v1 s1 hR1
  have cm := core_mem s1
  have cr := core_r s1
  generalize isa.runBlock encCore s1 = s2 at c1 cm cr hk ⊢
  refine ⟨?_, ?_, ?_, ?_, hk⟩
  · simp only [vecFin]; run
    rw [cm, lm, cr, lr, c1, l0, add_ofNat_zero]
    congr 1
    apply eq_encode_of _ _ 4 (by simp) (by simp)
    intro i hi j hj hp
    simp only [List.getElem_ofFn]
    rw [encCore_grp _ i j hi hj]
    simp only [grp, loadV, read_getD _ _ 12 _ (by omega : 3 * i < 12),
      read_getD _ _ 12 _ (by omega : 3 * i + 1 < 12), read_getD _ _ 12 _ (by omega : 3 * i + 2 < 12)]
  · simp only [vecFin]; run; rw [cr, lr]
  · simp only [vecFin]; run; rw [cr, lr]
  · simp only [vecFin]; run; rw [cr, lr]

/-! ## Short groups -/

abbrev ib (s : State) (k : Nat) : Byte := s.mem (s.r 1 + BitVec.ofNat 32 k)

theorem load1_v0 (s : State) : let t := isa.runBlock encLoad1 s
    t.v 0 0 = ib s 0 ∧ t.v 0 1 = 0 ∧ t.v 0 2 = 0 := by
  simp only [encLoad1]; run
  simp only [insV, ib]
  simp (config := {decide := true}) only [if_true]
  generalize s.mem (s.r 1 + BitVec.ofNat 32 0) = a
  refine ⟨?_, ?_, ?_⟩ <;> bv_decide

theorem load2_v0 (s : State) : let t := isa.runBlock encLoad2 s
    t.v 0 0 = ib s 0 ∧ t.v 0 1 = ib s 1 ∧ t.v 0 2 = 0 := by
  simp only [encLoad2]; run
  simp only [insV, ib]
  simp (config := {decide := true}) only [if_true]
  generalize s.mem (s.r 1 + BitVec.ofNat 32 0) = a
  generalize s.mem (s.r 1 + BitVec.ofNat 32 1) = b
  refine ⟨?_, ?_, ?_⟩ <;> bv_decide

theorem load3_v0 (s : State) : let t := isa.runBlock encLoad3 s
    t.v 0 0 = ib s 0 ∧ t.v 0 1 = ib s 1 ∧ t.v 0 2 = ib s 2 := by
  simp only [encLoad3]; run
  simp only [insV, ib]
  simp (config := {decide := true}) only [if_true]
  generalize s.mem (s.r 1 + BitVec.ofNat 32 0) = a
  generalize s.mem (s.r 1 + BitVec.ofNat 32 1) = b
  generalize s.mem (s.r 1 + BitVec.ofNat 32 2) = c
  refine ⟨?_, ?_, ?_⟩ <;> bv_decide

/-- A load followed by the core puts the group's chars in the low lane of v1. -/
theorem load_core (ld : List Instr) (hr : ld.all (rIn [4, 5]) = true) (hv : ld.all (vIn [0]) = true)
    (hm : ld.all noStore = true) (s : State) (hR : EncRegs s) (x y z : Byte)
    (h : let t := isa.runBlock ld s; t.v 0 0 = x ∧ t.v 0 1 = y ∧ t.v 0 2 = z) :
    let u := isa.runBlock (ld ++ encCore) s
    [u.v 1 0, u.v 1 1, u.v 1 2, u.v 1 3] = encodeGroup x y z ∧
    u.mem = s.mem ∧ (∀ r : Reg, r ∉ [4, 5] → u.r r = s.r r) := by
  intro u
  have hR1 : EncRegs (isa.runBlock ld s) := encRegs_of (fun k hk => v_block [0] hv s k (by
    simp only [List.mem_singleton]; rintro rfl; revert hk; decide)) hR
  obtain ⟨h0, h1, h2⟩ := h
  have hu : u = isa.runBlock encCore (isa.runBlock ld s) := isa.runBlock_append ld encCore s
  refine ⟨?_, by rw [hu, core_mem, mem_block hm], fun r hr' => by rw [hu, core_r, r_block _ hr s r hr']⟩
  have g := fun j (hj : j < 4) => encCore_grp ((isa.runBlock ld s).v 0) 0 j (by omega) hj
  have g0 := g 0 (by omega); have g1 := g 1 (by omega); have g2 := g 2 (by omega); have g3 := g 3 (by omega)
  simp only [Nat.mul_zero, Nat.zero_add] at g0 g1 g2 g3
  rw [hu, encCore_v1 _ hR1]
  rw [show (⟨0, by omega⟩ : Fin 16) = 0 from rfl, show (⟨1, by omega⟩ : Fin 16) = 1 from rfl,
    show (⟨2, by omega⟩ : Fin 16) = 2 from rfl, h0, h1, h2] at g0 g1 g2 g3
  show [encMapB _, encMapB _, encMapB _, encMapB _] = _
  rw [show (3 : Fin 16) = ⟨3, by omega⟩ from rfl, g0, g1, g2, g3]
  simp [encodeGroup]

/-- The low lane of a vector, as `vext` reads it. -/
theorem w32_low (v : V) : w32 v 0 = v 3 ++ v 2 ++ v 1 ++ v 0 := rfl

theorem ext_bytes (a b c d : Byte) :
    let w : BitVec 32 := d ++ c ++ b ++ a
    w.extractLsb' 0 8 = a ∧ w.extractLsb' 8 8 = b ∧ w.extractLsb' 16 8 = c ∧ w.extractLsb' 24 8 = d ∧
    (w >>> 16).extractLsb' 0 8 = c ∧
    (w &&& 0xffff ||| 0x3d3d0000).extractLsb' 0 8 = a ∧ (w &&& 0xffff ||| 0x3d3d0000).extractLsb' 8 8 = b ∧
    (w &&& 0xffff ||| 0x3d3d0000).extractLsb' 16 8 = 61 ∧ (w &&& 0xffff ||| 0x3d3d0000).extractLsb' 24 8 = 61 ∧
    (w &&& 0xffffff ||| 0x3d000000).extractLsb' 0 8 = a ∧ (w &&& 0xffffff ||| 0x3d000000).extractLsb' 8 8 = b ∧
    (w &&& 0xffffff ||| 0x3d000000).extractLsb' 16 8 = c ∧ (w &&& 0xffffff ||| 0x3d000000).extractLsb' 24 8 = 61 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_decide

theorem le4 (x : BitVec 32) : le x 4 = [x.extractLsb' 0 8, x.extractLsb' 8 8, x.extractLsb' 16 8, x.extractLsb' 24 8] := rfl
theorem le2 (x : BitVec 32) : le x 2 = [x.extractLsb' 0 8, x.extractLsb' 8 8] := rfl
theorem le1 (x : BitVec 32) : le x 1 = [x.extractLsb' 0 8] := rfl

theorem le_ext4 (v : V) : le (w32 v 0) 4 = [v 0, v 1, v 2, v 3] := by
  obtain ⟨a, b, c, d, -⟩ := ext_bytes (v 0) (v 1) (v 2) (v 3)
  rw [w32_low, le4, a, b, c, d]
theorem le_ext2 (v : V) : le (w32 v 0) 2 = [v 0, v 1] := by
  obtain ⟨a, b, -⟩ := ext_bytes (v 0) (v 1) (v 2) (v 3)
  rw [w32_low, le2, a, b]
theorem le_ext_hi (v : V) : le (w32 v 0 >>> 16) 1 = [v 2] := by
  obtain ⟨-, -, -, -, h, -⟩ := ext_bytes (v 0) (v 1) (v 2) (v 3)
  rw [w32_low, le1, h]
theorem le_pad1 (v : V) : le ((w32 v 0 &&& 0xffff) ||| 0x3d3d0000) 4 = [v 0, v 1, 61, 61] := by
  obtain ⟨-, -, -, -, -, a, b, c, d, -⟩ := ext_bytes (v 0) (v 1) (v 2) (v 3)
  rw [w32_low, le4, a, b, c, d]
theorem le_pad2 (v : V) : le ((w32 v 0 &&& 0xffffff) ||| 0x3d000000) 4 = [v 0, v 1, v 2, 61] := by
  obtain ⟨-, -, -, -, -, -, -, -, -, a, b, c, d⟩ := ext_bytes (v 0) (v 1) (v 2) (v 3)
  rw [w32_low, le4, a, b, c, d]

theorem padChar_eq : padChar = 61 := by decide

theorem read3 (s : State) : s.mem.read (s.r 1) 3 = [ib s 0, ib s 1, ib s 2] := by
  simp [Arm32.Mem32.read, List.ofFn_succ, ib]
theorem read2 (s : State) : s.mem.read (s.r 1) 2 = [ib s 0, ib s 1] := by
  simp [Arm32.Mem32.read, List.ofFn_succ, ib]
theorem read1 (s : State) : s.mem.read (s.r 1) 1 = [ib s 0] := by
  simp [Arm32.Mem32.read, List.ofFn_succ, ib]

def groupFin : List Instr := [ vext 4 1, st32 0 0 4, addi 1 1 3, addi 0 0 4, subi 2 2 3 ]
theorem encGroupBody_split : encGroupBody = (encLoad3 ++ encCore) ++ groupFin := rfl

theorem group_step (s : State) (hR : EncRegs s) : EncStep 3 s (isa.runBlock encGroupBody s) := by
  have hk : Kept s (isa.runBlock encGroupBody s) := kept_block (by decide) (by decide) s
  rw [encGroupBody_split, Isa.runBlock_append] at hk ⊢
  obtain ⟨g, um, ur⟩ := load_core encLoad3 (by decide) (by decide) (by decide) s hR _ _ _ (load3_v0 s)
  generalize isa.runBlock (encLoad3 ++ encCore) s = u at g um ur hk ⊢
  refine ⟨?_, ?_, ?_, ?_, hk⟩
  · simp only [groupFin]; run
    rw [le_ext4, g, um, ur 0 (by decide), add_ofNat_zero, read3]; simp [VB64.encode]
  · simp only [groupFin]; run; rw [ur 0 (by decide)]
  · simp only [groupFin]; run; rw [ur 1 (by decide)]
  · simp only [groupFin]; run; rw [ur 2 (by decide)]

theorem tail_step (pad : Bool) (r : Nat) (hr : r = 1 ∨ r = 2) (s : State) (hR : EncRegs s) :
    TailStep pad r s (isa.runBlock (encTail pad r) s) := by
  have hk : Kept s (isa.runBlock (encTail pad r) s) := by
    rcases hr with rfl | rfl <;> cases pad <;> exact kept_block (by decide) (by decide) s
  rcases hr with rfl | rfl
  · obtain ⟨g, um, ur⟩ := load_core encLoad1 (by decide) (by decide) (by decide) s hR _ _ _ (load1_v0 s)
    simp only [encTail, if_true, Isa.runBlock_append (M := isa) (a := encLoad1 ++ encCore)] at hk ⊢
    generalize isa.runBlock (encLoad1 ++ encCore) s = u at g um ur hk ⊢
    simp only [encodeGroup, List.cons.injEq, and_true] at g
    refine ⟨?_, ?_, hk⟩
    · rw [read1]
      cases pad <;> simp only [encTailFin] <;> run <;> rw [um, ur 0 (by decide), add_ofNat_zero]
      · rw [le_ext2, g.1, g.2.1]; simp [enc, VB64.encodeRaw, encodeGroup]
      · rw [le_pad1, g.1, g.2.1]; simp [enc, VB64.encode, encodeGroup, padChar_eq]
    · cases pad <;> simp only [encTailFin] <;> run <;> rw [ur 0 (by decide)] <;> simp [encCap]
  · obtain ⟨g, um, ur⟩ := load_core encLoad2 (by decide) (by decide) (by decide) s hR _ _ _ (load2_v0 s)
    simp only [encTail, show ¬(2 : Nat) = 1 by decide, if_false,
      Isa.runBlock_append (M := isa) (a := encLoad2 ++ encCore)] at hk ⊢
    generalize isa.runBlock (encLoad2 ++ encCore) s = u at g um ur hk ⊢
    simp only [encodeGroup, List.cons.injEq, and_true] at g
    refine ⟨?_, ?_, hk⟩
    · rw [read2]
      cases pad <;> simp only [encTailFin] <;> run <;> rw [um, ur 0 (by decide), add_ofNat_zero]
      · have w := write_append s.mem (s.r 0) [u.v 1 0, u.v 1 1] [u.v 1 2] (by simp)
        simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at w
        rw [le_ext2, le_ext_hi, w, g.1, g.2.1, g.2.2.1]; simp [enc, VB64.encodeRaw, encodeGroup]
      · rw [le_pad2, g.1, g.2.1, g.2.2.1]; simp [enc, VB64.encode, encodeGroup, padChar_eq]
    · cases pad <;> simp only [encTailFin] <;> run <;> rw [ur 0 (by decide)] <;> simp [encCap]

/-! ## The whole function -/

/-- Caller obligations: buffers do not wrap around the address space and the
    output does not overlap the input. -/
structure EncPre (pad : Bool) (s : State) : Prop where
  src : (s.r 1).toNat + (s.r 2).toNat < 2 ^ 32
  dst : (s.r 0).toNat + encCap pad (s.r 2).toNat < 2 ^ 32
  disj : (s.r 0).toNat + encCap pad (s.r 2).toNat ≤ (s.r 1).toNat ∨
         (s.r 1).toNat + (s.r 2).toNat ≤ (s.r 0).toNat

abbrev inp (s₀ : State) : List Byte := s₀.mem.read (s₀.r 1) (s₀.r 2).toNat

structure EncInv (s₀ : State) (j : Nat) (s : State) : Prop where
  regs : EncRegs s
  mod3 : j % 3 = 0
  le : j ≤ (s₀.r 2).toNat
  r0 : s.r 0 = s₀.r 0 + BitVec.ofNat 32 (j / 3 * 4)
  r1 : s.r 1 = s₀.r 1 + BitVec.ofNat 32 j
  r2 : s.r 2 = BitVec.ofNat 32 ((s₀.r 2).toNat - j)
  r3 : s.r 3 = s₀.r 0
  mem : s.mem = s₀.mem.write (s₀.r 0) (VB64.encode ((inp s₀).take j))

theorem enc_len {s₀ s : State} {j : Nat} (hI : EncInv s₀ j s) :
    (VB64.encode ((inp s₀).take j)).length = j / 3 * 4 := by
  rw [encode_length]; simp; have := hI.mod3; have := hI.le; omega

theorem enc_read {pad : Bool} {s₀ s : State} {j c : Nat} (hp : EncPre pad s₀) (hI : EncInv s₀ j s)
    (hc : j + c ≤ (s₀.r 2).toNat) : s.mem.read (s.r 1) c = ((inp s₀).drop j).take c := by
  have hlen := enc_len hI
  have hcap := encCap_ge pad (s₀.r 2).toNat
  rw [hI.mem, hI.r1, read_write_disjoint, read_sub _ _ _ _ _ hc]
  · rw [toNat_add_of_lt32 (by have := hp.src; omega)]; have := hp.src; omega
  · have := hp.dst; rw [hlen]; omega
  · rw [toNat_add_of_lt32 (by have := hp.src; omega), hlen]; have := hp.disj; omega

theorem enc_advance {pad : Bool} {s₀ s s' : State} {j c : Nat} (hp : EncPre pad s₀) (hI : EncInv s₀ j s)
    (hc3 : c % 3 = 0) (hc : j + c ≤ (s₀.r 2).toNat) (hS : EncStep c s s') : EncInv s₀ (j + c) s' := by
  have hn := (s₀.r 2).isLt
  have hm := hI.mod3
  have hle := hI.le
  have hlen := enc_len hI
  refine ⟨encRegs_of hS.kept.v hI.regs, by omega, hc, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hS.r0, hI.r0, BitVec.add_assoc, ofNat_add_ofNat32]; congr 2; omega
  · rw [hS.r1, hI.r1, BitVec.add_assoc, ofNat_add_ofNat32]
  · rw [hS.r2, hI.r2, ofNat_sub_ofNat32 _ _ (by omega) (by omega)]; congr 1; omega
  · rw [hS.kept.r3, hI.r3]
  · rw [hS.mem, enc_read hp hI hc, hI.r0]
    conv => lhs; rw [hI.mem]
    rw [← hlen, write_append, ← encode_append _ _ (by simp; omega), ← List.take_add]
    have := hp.dst; have := encCap_ge pad (s₀.r 2).toNat; rw [encode_length, encode_length]; simp
    omega

/-- What the code after the loops establishes. -/
def EncDone (pad : Bool) (s₀ s : State) : Prop :=
  s.mem = s₀.mem.write (s₀.r 0) (enc pad (inp s₀)) ∧
  s.r 0 = s₀.r 0 + BitVec.ofNat 32 (encCap pad (s₀.r 2).toNat) ∧ s.r 3 = s₀.r 0

theorem enc_tail {pad : Bool} {s₀ s s' : State} {j r : Nat} (hp : EncPre pad s₀) (hI : EncInv s₀ j s)
    (hr : j + r = (s₀.r 2).toNat) (hS : TailStep pad r s s') : EncDone pad s₀ s' := by
  have hlen := enc_len hI
  have hcap := encCap_add pad j r hI.mod3
  rw [hr] at hcap
  refine ⟨?_, ?_, by rw [hS.kept.r3, hI.r3]⟩
  · rw [hS.mem, enc_read hp hI (by omega), hI.r0]
    conv => lhs; rw [hI.mem]
    rw [← hlen, write_append, ← enc_append _ _ _ (by simp; have := hI.mod3; have := hI.le; omega),
      ← List.take_add, show j + r = (s₀.r 2).toNat from hr, List.take_of_length_le (by simp)]
    have := hp.dst
    rw [hlen, enc_length]; simp only [List.length_take, List.length_drop, read_length]
    rw [show min r ((s₀.r 2).toNat - j) = r by omega]; omega
  · rw [hS.r0, hI.r0, BitVec.add_assoc, ofNat_add_ofNat32, hcap]

def encSetup : List Instr := [ mov 3 0 ] ++ encConsts

theorem enc_setup (s₀ : State) : EncInv s₀ 0 (isa.runBlock encSetup s₀) := by
  have hr : ∀ r, r ≠ 3 → (isa.runBlock encSetup s₀).r r = s₀.r r := fun r h =>
    r_block [3] (by decide_alphabet) s₀ r (by simpa using h)
  refine ⟨?_, rfl, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · constructor <;> (simp only [encSetup, encConsts]; run)
  · rw [hr 0 (by decide)]; simp
  · rw [hr 1 (by decide)]; simp
  · rw [hr 2 (by decide)]; simp
  · simp only [encSetup, encConsts]; run
  · rw [mem_block (by decide_alphabet)]; simp [write_nil, VB64.encode]

theorem enc_loop {pad : Bool} (body : List Instr) (rd c : Nat) (hrd : c ≤ rd) (h32 : rd < 2 ^ 32) (hc0 : 0 < c)
    (hc3 : c % 3 = 0) (hbody : ∀ s, EncRegs s → EncStep c s (isa.runBlock body s)) {s₀ : State}
    (hp : EncPre pad s₀) {s : State} {j : Nat} (hI : EncInv s₀ j s) :
    isa.Terminates (.while (.geu 2 rd) (.block body)) s
      (fun s => ∃ j, EncInv s₀ j s ∧ (s₀.r 2).toNat - j < rd) := by
  have hn := (s₀.r 2).isLt
  refine (Isa.while_rule (M := isa) (fun k t => EncInv s₀ (j + c * k) t) ((s₀.r 2).toNat + 1) ?_ ?_ 0 s
    (by simpa using hI)).mono ?_
  · intro k t hI ht
    have := hI.le
    have : k ≤ c * k := Nat.le_mul_of_pos_left k hc0
    omega
  · intro k t hI ht
    rw [test_geu h32 (by omega) hI.r2] at ht; simp at ht
    apply Isa.block_rule
    have := enc_advance hp hI hc3 (by have := hI.le; omega) (hbody t hI.regs)
    rwa [show j + c * (k + 1) = j + c * k + c by rw [Nat.mul_succ]; omega]
  · intro t ⟨k, hk, ht⟩
    refine ⟨_, hk, ?_⟩
    rw [test_geu h32 (by omega) hk.r2] at ht; simp at ht; omega

/-- Functional correctness of the encoders: they terminate, return the
    encoded length, and memory afterwards is the initial memory with exactly
    the spec's encoding written at dst. -/
theorem encodeWith_correct (pad : Bool) (s₀ : State) (hp : EncPre pad s₀) :
    isa.Terminates (encodeWith pad) s₀ (fun s' =>
      s'.r 0 = BitVec.ofNat 32 (encCap pad (s₀.r 2).toNat) ∧
      s'.mem = s₀.mem.write (s₀.r 0) (enc pad (s₀.mem.read (s₀.r 1) (s₀.r 2).toNat))) := by
  have hn := (s₀.r 2).isLt
  apply Isa.seq_rule (EncDone pad s₀)
  · apply Isa.seq_rule (EncInv s₀ 0) (Isa.block_rule (enc_setup s₀))
    intro s₁ h₁
    apply Isa.seq_rule _ (enc_loop encVecBody 16 12 (by omega) (by omega) (by omega) rfl vec_step hp h₁)
    rintro s₂ ⟨j, h₂, -⟩
    apply Isa.seq_rule _ (enc_loop encGroupBody 3 3 (by omega) (by omega) (by omega) rfl group_step hp h₂)
    rintro s ⟨j, hI, hlt⟩
    have hle := hI.le
    apply Isa.ite_rule <;> intro h1 <;> rw [test_eqi (by omega) (by omega) hI.r2] at h1 <;> simp at h1
    · exact Isa.block_rule (enc_tail hp hI (by omega) (tail_step pad 1 (by simp) s hI.regs))
    apply Isa.ite_rule <;> intro h2 <;> rw [test_eqi (by omega) (by omega) hI.r2] at h2 <;> simp at h2
    · exact Isa.block_rule (enc_tail hp hI (by omega) (tail_step pad 2 (by simp) s hI.regs))
    · apply Isa.block_rule
      have hj : j = (s₀.r 2).toNat := by omega
      refine ⟨?_, ?_, hI.r3⟩
      · show s.mem = _
        rw [hI.mem, hj, List.take_of_length_le (by simp), enc_full _ _ (by simp; have := hI.mod3; omega)]
      · show s.r 0 = _
        have := encCap_add pad j 0 hI.mod3
        rw [Nat.add_zero, show encCap pad 0 = 0 by cases pad <;> rfl, Nat.add_zero] at this
        rw [hI.r0, ← hj, this]
  · intro s ⟨hm, h0, h3⟩
    apply Isa.block_rule
    simp only [encodeFinal]; run
    refine ⟨?_, hm⟩
    rw [h0, h3]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_add]; omega

/-- `vb64_encode`, with the standard alphabet. -/
theorem encode_correct (s₀ : State) (hp : EncPre true s₀) :
    isa.Terminates encode s₀ (fun s' =>
      s'.r 0 = BitVec.ofNat 32 (encCap true (s₀.r 2).toNat) ∧
      s'.mem = s₀.mem.write (s₀.r 0) (VB64.encode (s₀.mem.read (s₀.r 1) (s₀.r 2).toNat))) :=
  encodeWith_correct true s₀ hp

/-- `vb64url_encode`, with the URL-safe alphabet. -/
theorem encodeRaw_correct (s₀ : State) (hp : EncPre false s₀) :
    isa.Terminates encodeRaw s₀ (fun s' =>
      s'.r 0 = BitVec.ofNat 32 (encCap false (s₀.r 2).toNat) ∧
      s'.mem = s₀.mem.write (s₀.r 0) (VB64.encodeRaw (s₀.mem.read (s₀.r 1) (s₀.r 2).toNat))) :=
  encodeWith_correct false s₀ hp

end VB64.Wasm
