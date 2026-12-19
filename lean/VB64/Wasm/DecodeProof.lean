import VB64.Wasm.EncodeProof

/-! # WebAssembly decode: the vector core and the blocks around it -/

set_option linter.all false

namespace VB64.Wasm
open Instr
open Arm32 (toNat_add_of_lt32 ofNat_add_ofNat32 ofNat_sub_ofNat32)
open Arm32.Mem32 (read_length read_getD read_write_disjoint read_sub write_append write_nil)

variable [A : Alphabet]

/-! ## One lane -/

/-- Error lane: nonzero iff the char is outside the alphabet. -/
def errLane (c : Byte) : Byte :=
  swizzleV (vecOf decLutLo) (fun _ => c &&& 0x0f) 0 &&& swizzleV (vecOf decLutHi) (fun _ => c >>> 4) 0

/-- What `decCompare` adds to the high nibble. -/
def cmpLane (c : Byte) : Byte :=
  match A with
  | .std => if c = 0x2f then 0xFF else 0
  | .url => if c.slt 0x5f then 0xFF else 0

/-- Value lane: the sextet, for alphabet chars. -/
def valLane (c : Byte) : Byte :=
  c + swizzleV (vecOf decLutRoll) (fun _ => cmpLane c + (c >>> 4)) 0

theorem errLane_zero : ∀ c : Byte, errLane c = 0 ↔ qok c = true := by decide_alphabet
theorem valLane_ok : ∀ c : Byte, qok c = true → valLane c = (qval c).setWidth 8 := by decide_alphabet
theorem qok_A : qok 65 = true := by decide_alphabet
theorem qval_A : qval 65 = 0 := by decide_alphabet
@[simp] theorem qok_A' : qok (65#8) = true := qok_A

/-! ## The core -/

def packV (v : V) : V :=
  swizzleV (lane (· ||| ·) (lane (· ||| ·) (lane (· ||| ·)
      (ofW32 fun j => w32 (lane (· &&& ·) v (vecOf (dwords 0x3f))) j <<< 18)
      (ofW32 fun j => w32 (lane (· &&& ·) v (vecOf (dwords 0x3f00))) j <<< 4))
      (ofW32 fun j => w32 (lane (· &&& ·) v (vecOf (dwords 0x3f0000))) j >>> 10))
      (ofW32 fun j => w32 v j >>> 24)) (vecOf decPack)

set_option maxHeartbeats 2000000 in
theorem pack_lane (u : Fin 16 → BitVec 6) (g j : Nat) (hg : g < 4) (hj : j < 3) :
    packV (fun i => (u i).setWidth 8) ⟨3 * g + j, by omega⟩ =
      (bytesOf (u ⟨4 * g, by omega⟩ ++ u ⟨4 * g + 1, by omega⟩ ++
        u ⟨4 * g + 2, by omega⟩ ++ u ⟨4 * g + 3, by omega⟩)).getD j 0 := by
  rcases g with _ | _ | _ | _ | g <;> rcases j with _ | _ | _ | j
  all_goals first
    | omega
    | (simp only [packV, swizzleV, lane, ofW32, w32, bytesOf, vecOf_dwords]
       simp (config := {decide := true}) [vecOf, decPack, bytes16, List.getD_cons_succ, List.getD_cons_zero]
       bv_decide)

def coreOut (v : V) : V := packV fun i => valLane (v i)

theorem coreOut_lane (v : V) (h : ∀ i, qok (v i) = true) (g j : Nat) (hg : g < 4) (hj : j < 3) :
    coreOut v ⟨3 * g + j, by omega⟩ = (quadBytes (v ⟨4 * g, by omega⟩) (v ⟨4 * g + 1, by omega⟩)
      (v ⟨4 * g + 2, by omega⟩) (v ⟨4 * g + 3, by omega⟩)).getD j 0 := by
  rw [show coreOut v = packV fun i => (qval (v i)).setWidth 8 by
    unfold coreOut; congr 1; funext i; exact valLane_ok _ (h i)]
  exact pack_lane _ g j hg hj

structure DecRegs (s : State) : Prop where
  c6 : s.v 6 = vecOf (splat 0x0f)
  c7 : s.v 7 = vecOf (dwords 0x3f)
  c8 : s.v 8 = vecOf (dwords 0x3f00)
  c9 : s.v 9 = vecOf (dwords 0x3f0000)
  c10 : s.v 10 = vecOf decLutLo
  c11 : s.v 11 = vecOf decLutHi
  c12 : s.v 12 = vecOf (splat char63)
  c13 : s.v 13 = vecOf decLutRoll
  c14 : s.v 14 = vecOf decPack
  c15 : s.v 15 = vecOf (splat 65)

theorem decRegs_of {s s' : State} (h : ∀ k : VReg, 6 ≤ k.val → s'.v k = s.v k) (hR : DecRegs s) : DecRegs s' :=
  { c6 := by rw [h 6 (by decide), hR.c6]
    c7 := by rw [h 7 (by decide), hR.c7]
    c8 := by rw [h 8 (by decide), hR.c8]
    c9 := by rw [h 9 (by decide), hR.c9]
    c10 := by rw [h 10 (by decide), hR.c10]
    c11 := by rw [h 11 (by decide), hR.c11]
    c12 := by rw [h 12 (by decide), hR.c12]
    c13 := by rw [h 13 (by decide), hR.c13]
    c14 := by rw [h 14 (by decide), hR.c14]
    c15 := by rw [h 15 (by decide), hR.c15] }

def clsA : List Instr :=
  [ vshr 1 0 4, vand 2 0 6, swizzle 2 10 2, swizzle 3 11 1, vand 2 2 3, vor 5 5 2 ]
def clsB : List Instr := [ vadd 3 3 1, swizzle 3 13 3, vadd 0 0 3 ]
def packOps : List Instr :=
  [ vand 1 0 7, wshl 1 1 18, vand 2 0 8, wshl 2 2 4, vand 3 0 9, wshr 3 3 10, wshr 4 0 24,
    vor 1 1 2, vor 1 1 3, vor 1 1 4, swizzle 0 1 14 ]
theorem decCore_split : decCore = clsA ++ decCompare ++ clsB ++ packOps := by cases A <;> rfl

theorem clsA_spec (s : State) (hR : DecRegs s) : let t := isa.runBlock clsA s
    t.v 0 = s.v 0 ∧ t.v 1 = (fun i => s.v 0 i >>> 4) ∧
    t.v 5 = lane (· ||| ·) (s.v 5) (fun i => errLane (s.v 0 i)) := by
  simp only [clsA]; run
  refine ⟨trivial, trivial, ?_⟩
  rw [hR.c6, hR.c10, hR.c11]
  funext i; simp only [lane, errLane, swizzleV, vecOf_splat]; rfl

theorem compare_v3 (s : State) (h : s.v 12 = vecOf (splat char63)) :
    (isa.runBlock decCompare s).v 3 = fun i => cmpLane (s.v 0 i) := by
  cases A <;> (simp only [decCompare]; run; rw [h]; funext i; simp only [lane, cmpLane, vecOf_splat, char63]; rfl)

theorem clsB_v0 (s : State) (h13 : s.v 13 = vecOf decLutRoll) (c : V) (h3 : s.v 3 = fun i => cmpLane (c i))
    (h1 : s.v 1 = fun i => c i >>> 4) (h0 : s.v 0 = c) :
    (isa.runBlock clsB s).v 0 = fun i => valLane (c i) := by
  simp only [clsB]; run
  rw [h13, h3, h1, h0]; rfl

theorem packOps_v0 (s : State) (hR : DecRegs s) : (isa.runBlock packOps s).v 0 = packV (s.v 0) := by
  simp only [packOps]; run
  rw [hR.c7, hR.c8, hR.c9, hR.c14]; rfl

theorem vframe {is : List Instr} (h : is.all (vIn [0, 1, 2, 3, 4, 5]) = true) (s : State) :
    ∀ k : VReg, 6 ≤ k.val → (isa.runBlock is s).v k = s.v k := fun k hk => v_block _ h s k (not_low hk)

theorem decCore_spec (s : State) (hR : DecRegs s) : let t := isa.runBlock decCore s
    t.v 0 = coreOut (s.v 0) ∧ t.v 5 = lane (· ||| ·) (s.v 5) (fun i => errLane (s.v 0 i)) := by
  rw [decCore_split, Isa.runBlock_append, Isa.runBlock_append, Isa.runBlock_append]
  obtain ⟨a0, a1, a5⟩ := clsA_spec s hR
  have aR := decRegs_of (vframe (is := clsA) (by decide) s) hR
  generalize isa.runBlock clsA s = s1 at a0 a1 a5 aR ⊢
  have b3 := compare_v3 s1 aR.c12
  have bv := fun r hr => v_block [3] (is := decCompare) (by decide_alphabet) s1 r hr
  have bR := decRegs_of (vframe (is := decCompare) (by decide_alphabet) s1) aR
  generalize isa.runBlock decCompare s1 = s2 at b3 bv bR ⊢
  have c0 := clsB_v0 s2 bR.c13 (s.v 0) (by rw [b3, a0]) (by rw [bv 1 (by decide), a1]) (by rw [bv 0 (by decide), a0])
  have cv := fun r hr => v_block [0, 3] (is := clsB) (by decide) s2 r hr
  have cR := decRegs_of (vframe (is := clsB) (by decide) s2) bR
  generalize isa.runBlock clsB s2 = s3 at c0 cv cR ⊢
  refine ⟨by rw [packOps_v0 s3 cR, c0]; rfl, ?_⟩
  rw [v_block [0, 1, 2, 3, 4] (is := packOps) (by decide) s3 5 (by decide), cv 5 (by decide), bv 5 (by decide), a5]

/-! ## Errors -/

/-- An error was seen: a nonzero byte in v5, or a nonzero r7. -/
def errOf (s : State) : Prop := s.r 7 ≠ 0 ∨ ∃ i, s.v 5 i ≠ 0

theorem or_lane_ne (a b : V) : (∃ i, lane (· ||| ·) a b i ≠ 0) ↔ (∃ i, a i ≠ 0) ∨ (∃ i, b i ≠ 0) := by
  simp only [lane, ne_eq]
  constructor
  · rintro ⟨i, hi⟩
    by_cases ha : a i = 0
    · exact Or.inr ⟨i, fun hb => hi (by rw [ha, hb]; rfl)⟩
    · exact Or.inl ⟨i, ha⟩
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩) <;> refine ⟨i, fun h => hi ?_⟩ <;> bv_decide

theorem errLane_ne (v : V) : (∃ i, errLane (v i) ≠ 0) ↔ ¬∀ i, qok (v i) = true := by
  simp only [ne_eq, errLane_zero, Classical.not_forall]

/-! ## Loop bodies -/

/-- Everything a block keeps besides the cursors. -/
structure DKept (s s' : State) : Prop where
  r3 : s'.r 3 = s.r 3
  r8 : s'.r 8 = s.r 8
  r9 : s'.r 9 = s.r 9
  v : ∀ k : VReg, 6 ≤ k.val → s'.v k = s.v k

theorem dkept_block {is : List Instr} (hr : is.all (rIn [0, 1, 2, 4, 5, 6, 7]) = true)
    (hv : is.all (vIn [0, 1, 2, 3, 4, 5]) = true) (s : State) : DKept s (isa.runBlock is s) :=
  ⟨r_block _ hr s 3 (by decide), r_block _ hr s 8 (by decide), r_block _ hr s 9 (by decide), vframe hv s⟩

/-- What a decode loop body does with a chunk of `c` chars. -/
structure DecStep (c : Nat) (s s' : State) : Prop where
  mem : ∃ out : List Byte, out.length = c / 4 * 3 ∧ s'.mem = s.mem.write (s.r 0) out ∧
    ((s.mem.read (s.r 1) c).all qok = true → out = VB64.decodeBody (s.mem.read (s.r 1) c))
  err : errOf s' ↔ errOf s ∨ (s.mem.read (s.r 1) c).all qok = false
  r0 : s'.r 0 = s.r 0 + BitVec.ofNat 32 (c / 4 * 3)
  r1 : s'.r 1 = s.r 1 + BitVec.ofNat 32 c
  r2 : s'.r 2 = s.r 2 - BitVec.ofNat 32 c
  kept : DKept s s'

theorem all_ofFn_qok (v : V) : (List.ofFn v).all qok = true ↔ ∀ i, qok (v i) = true := by
  rw [List.all_eq_true]; constructor
  · intro h i; exact h _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
  · intro h a ha; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha; exact h i

theorem coreOut_body (v : V) (h : ∀ i, qok (v i) = true) :
    (List.ofFn (coreOut v)).take 12 = VB64.decodeBody (List.ofFn v) := by
  apply eq_decodeBody_of _ _ 4 (by simp) (by simp)
  intro i hi j hj hp
  simp only [List.getElem_take, List.getElem_ofFn]
  rw [show (⟨3 * i + j, by simp at hp; omega⟩ : Fin 16) = ⟨3 * i + j, by omega⟩ from rfl, coreOut_lane v h i j hi hj]
  simp only [dgrp, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [show 4 * i < 16 by omega, show 4 * i + 1 < 16 by omega, show 4 * i + 2 < 16 by omega,
    show 4 * i + 3 < 16 by omega]

def vecStore : List Instr := [ vstore64 0 0 0, vstore32 0 8 0, addi 1 1 16, addi 0 0 12, subi 2 2 16 ]
theorem decVecBody_split : decVecBody = [ vload 0 1 0 ] ++ decCore ++ vecStore := by cases A <;> rfl

theorem vecStore_mem (t : State) :
    (isa.runBlock vecStore t).mem = t.mem.write (t.r 0) ((List.ofFn (t.v 0)).take 12) := by
  simp only [vecStore]; run
  have w := write_append t.mem (t.r 0) ((List.ofFn (t.v 0)).take 8) (((List.ofFn (t.v 0)).drop 8).take 4) (by simp)
  rw [show ((List.ofFn (t.v 0)).take 8).length = 8 by simp, ← List.take_add] at w
  rw [add_ofNat_zero]; exact w

theorem decVec_step (s : State) (hR : DecRegs s) : DecStep 16 s (isa.runBlock decVecBody s) := by
  have hk : DKept s (isa.runBlock decVecBody s) := dkept_block (by decide_alphabet) (by decide_alphabet) s
  rw [decVecBody_split, Isa.runBlock_append, Isa.runBlock_append] at hk ⊢
  have l0 : (isa.runBlock [vload 0 1 0] s).v 0 = loadV s.mem (s.r 1) := by run; simp
  have l5 := v_block [0] (is := [vload 0 1 0]) (by decide) s 5 (by decide)
  have lm : (isa.runBlock [vload 0 1 0] s).mem = s.mem := mem_block (by decide) s
  have lr := fun r => r_block [] (is := [vload 0 1 0]) (by decide) s r (by simp)
  have lR := decRegs_of (vframe (is := [vload 0 1 0]) (by decide) s) hR
  generalize isa.runBlock [vload 0 1 0] s = s1 at l0 l5 lm lr lR hk ⊢
  obtain ⟨c0, c5⟩ := decCore_spec s1 lR
  have cm : (isa.runBlock decCore s1).mem = s1.mem := mem_block (by decide_alphabet) s1
  have cr := fun r => r_block [] (is := decCore) (by decide_alphabet) s1 r (by simp)
  generalize isa.runBlock decCore s1 = s2 at c0 c5 cm cr hk ⊢
  have hread : s.mem.read (s.r 1) 16 = List.ofFn (loadV s.mem (s.r 1)) := rfl
  have fr := fun r hr => r_block [0, 1, 2] (is := vecStore) (by decide) s2 r hr
  have fv := fun r => v_block [] (is := vecStore) (by decide) s2 r (by simp)
  refine ⟨⟨(List.ofFn (coreOut (loadV s.mem (s.r 1)))).take 12, by simp, ?_, ?_⟩, ?_, ?_, ?_, ?_, hk⟩
  · rw [vecStore_mem, c0, l0, cm, lm, cr, lr]
  · intro h; rw [hread] at h ⊢; exact coreOut_body _ ((all_ofFn_qok _).mp h)
  · unfold errOf
    rw [fr 7 (by decide), cr, lr, fv, c5, or_lane_ne, errLane_ne, l5, l0, hread, ← Bool.not_eq_true, all_ofFn_qok,
      or_assoc]
  · simp only [vecStore]; run; rw [cr, lr]
  · simp only [vecStore]; run; rw [cr, lr]
  · simp only [vecStore]; run; rw [cr, lr]

/-! ## Single quads -/

/-- Byte `k` of a word. -/
abbrev byte (x : BitVec 32) (k : Nat) : Byte := x.extractLsb' (8 * k) 8

/-- The four chars in r4 are in the alphabet. -/
def quadOk (x : BitVec 32) : Prop :=
  qok (byte x 0) = true ∧ qok (byte x 1) = true ∧ qok (byte x 2) = true ∧ qok (byte x 3) = true

theorem ins_ok (x : BitVec 32) : (∀ i, qok (insV (vecOf (splat 65)) x i) = true) ↔ quadOk x := by
  constructor
  · intro h; exact ⟨h 0, h 1, h 2, h 3⟩
  · rintro ⟨h0, h1, h2, h3⟩ i
    simp only [insV]
    split
    · rename_i hi
      obtain ⟨n, hn⟩ := i
      rcases n with _ | _ | _ | _ | n
      · exact h0
      · exact h1
      · exact h2
      · exact h3
      · exact absurd hi (by show ¬n + 1 + 1 + 1 + 1 < 4; omega)
    · rw [vecOf_splat]; exact qok_A

theorem w32_bytes (a b c d : Byte) :
    let w : BitVec 32 := d ++ c ++ b ++ a
    byte w 0 = a ∧ byte w 1 = b ∧ byte w 2 = c ∧ byte w 3 = d := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (simp only [byte]; bv_decide)

theorem decQuad_split : decQuad = [ vins 0 15 4 ] ++ decCore ++ [ vext 4 0 ] := rfl

/-- `decQuad` checks the four chars in r4 and leaves their three bytes there. -/
theorem quad_spec (s : State) (hR : DecRegs s) : let t := isa.runBlock decQuad s
    (errOf t ↔ errOf s ∨ ¬quadOk (s.r 4)) ∧
    (quadOk (s.r 4) → [byte (t.r 4) 0, byte (t.r 4) 1, byte (t.r 4) 2] =
      quadBytes (byte (s.r 4) 0) (byte (s.r 4) 1) (byte (s.r 4) 2) (byte (s.r 4) 3)) ∧
    t.mem = s.mem ∧ (∀ r : Reg, r ≠ 4 → t.r r = s.r r) ∧ (∀ k : VReg, 6 ≤ k.val → t.v k = s.v k) := by
  intro t
  have hm : t.mem = s.mem := mem_block (by decide_alphabet) s
  have hr : ∀ r : Reg, r ≠ 4 → t.r r = s.r r := fun r h => r_block [4] (by decide_alphabet) s r (by simpa using h)
  have hv := vframe (is := decQuad) (by decide_alphabet) s
  have ht : t = isa.runBlock [vext 4 0] (isa.runBlock decCore (isa.runBlock [vins 0 15 4] s)) := by
    simp only [t]; rw [decQuad_split, Isa.runBlock_append, Isa.runBlock_append]
  have l0 : (isa.runBlock [vins 0 15 4] s).v 0 = insV (vecOf (splat 65)) (s.r 4) := by run; rw [hR.c15]
  have l5 := v_block [0] (is := [vins 0 15 4]) (by decide) s 5 (by decide)
  have lR := decRegs_of (vframe (is := [vins 0 15 4]) (by decide) s) hR
  generalize isa.runBlock [vins 0 15 4] s = s1 at l0 l5 lR ht
  obtain ⟨c0, c5⟩ := decCore_spec s1 lR
  generalize isa.runBlock decCore s1 = s2 at c0 c5 ht
  have t4 : t.r 4 = w32 (s2.v 0) 0 := by rw [ht]; run
  have t5 : t.v 5 = s2.v 5 := by rw [ht]; run
  refine ⟨?_, ?_, hm, hr, hv⟩
  · unfold errOf
    rw [hr 7 (by decide), t5, c5, or_lane_ne, errLane_ne, l5, l0, ins_ok, or_assoc]
  · intro h
    have ok := (ins_ok (s.r 4)).mpr h
    have g := fun j hj => coreOut_lane _ ok 0 j (by omega) hj
    have g0 := g 0 (by omega); have g1 := g 1 (by omega); have g2 := g 2 (by omega)
    simp only [Nat.mul_zero, Nat.zero_add] at g0 g1 g2
    obtain ⟨b0, b1, b2, -⟩ := w32_bytes (s2.v 0 0) (s2.v 0 1) (s2.v 0 2) (s2.v 0 3)
    rw [t4, w32_low, b0, b1, b2, c0, l0]
    rw [show (0 : Fin 16) = ⟨0, by omega⟩ from rfl, show (1 : Fin 16) = ⟨1, by omega⟩ from rfl,
      show (2 : Fin 16) = ⟨2, by omega⟩ from rfl, g0, g1, g2]
    rfl

abbrev chr (s : State) (k : Nat) : Byte := s.mem (s.r 1 + BitVec.ofNat 32 k)

theorem store3_mem (t : State) : (isa.runBlock store3 t).mem =
    t.mem.write (t.r 0) [byte (t.r 4) 0, byte (t.r 4) 1, byte (t.r 4) 2] := by
  simp only [store3]; run
  have w := write_append t.mem (t.r 0) (le (t.r 4) 2) (le (t.r 4 >>> 16) 1) (by simp)
  rw [le_length] at w
  rw [add_ofNat_zero, w, le2, le1]
  have : (t.r 4 >>> 16).extractLsb' 0 8 = (t.r 4).extractLsb' 16 8 := by bv_decide
  rw [this]; rfl
theorem store3_r (t : State) (r : Reg) (hr : r ≠ 5) : (isa.runBlock store3 t).r r = t.r r :=
  r_block [5] (by decide) t r (by simpa using hr)
theorem store3_v (t : State) : (isa.runBlock store3 t).v = t.v := by
  funext r; exact v_block [] (by decide) t r (by simp)

theorem read4 (s : State) : s.mem.read (s.r 1) 4 = [chr s 0, chr s 1, chr s 2, chr s 3] := by
  simp [Arm32.Mem32.read, List.ofFn_succ, chr]

def groupAdv : List Instr := [ addi 1 1 4, addi 0 0 3, subi 2 2 4 ]
theorem decGroupBody_split : decGroupBody = [ ld32 4 1 0 ] ++ decQuad ++ store3 ++ groupAdv := by
  simp [decGroupBody, groupAdv]

theorem quadOk_iff (a b c d : Byte) : quadOk (d ++ c ++ b ++ a) ↔
    [a, b, c, d].all qok = true := by
  obtain ⟨b0, b1, b2, b3⟩ := w32_bytes a b c d
  simp only [quadOk, b0, b1, b2, b3, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]

theorem decGroup_step (s : State) (hR : DecRegs s) : DecStep 4 s (isa.runBlock decGroupBody s) := by
  have hk : DKept s (isa.runBlock decGroupBody s) := dkept_block (by decide_alphabet) (by decide_alphabet) s
  rw [decGroupBody_split, Isa.runBlock_append, Isa.runBlock_append, Isa.runBlock_append] at hk ⊢
  have l4 : (isa.runBlock [ld32 4 1 0] s).r 4 = chr s 3 ++ chr s 2 ++ chr s 1 ++ chr s 0 := by
    run; simp only [chr, add_ofNat_zero]; rfl
  have lm : (isa.runBlock [ld32 4 1 0] s).mem = s.mem := mem_block (by decide) s
  have lr := fun r hr => r_block [4] (is := [ld32 4 1 0]) (by decide) s r hr
  have lv : (isa.runBlock [ld32 4 1 0] s).v = s.v := by funext r; exact v_block [] (by decide) s r (by simp)
  have lR : DecRegs (isa.runBlock [ld32 4 1 0] s) := decRegs_of (fun k _ => congrFun lv k) hR
  generalize isa.runBlock [ld32 4 1 0] s = s1 at l4 lm lr lv lR hk ⊢
  obtain ⟨qe, qb, qm, qr, -⟩ := quad_spec s1 lR
  generalize isa.runBlock decQuad s1 = s2 at qe qb qm qr hk ⊢
  have sm := store3_mem s2
  have sr := store3_r s2
  have sv := store3_v s2
  generalize isa.runBlock store3 s2 = s3 at sm sr sv hk ⊢
  rw [l4, quadOk_iff] at qe qb
  have er : ∀ r : Reg, r ∉ [4, 5] → s3.r r = s.r r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [sr r hr.2, qr r hr.1, lr r (by simpa using hr.1)]
  refine ⟨⟨[byte (s2.r 4) 0, byte (s2.r 4) 1, byte (s2.r 4) 2], rfl, ?_, ?_⟩, ?_, ?_, ?_, ?_, hk⟩
  · rw [mem_block (is := groupAdv) (by decide), sm, qm, lm, qr 0 (by decide), lr 0 (by decide)]
  · intro h
    rw [read4] at h ⊢
    obtain ⟨b0, b1, b2, b3⟩ := w32_bytes (chr s 0) (chr s 1) (chr s 2) (chr s 3)
    rw [qb h, b0, b1, b2, b3]; simp [VB64.decodeBody]
  · unfold errOf at qe ⊢
    rw [r_block [0, 1, 2] (is := groupAdv) (by decide) s3 7 (by decide),
      v_block [] (is := groupAdv) (by decide) s3 5 (by simp), sr 7 (by decide), sv, qe, lr 7 (by decide), lv, read4,
      Bool.not_eq_true]
  · simp only [groupAdv]; run; rw [er 0 (by decide)]
  · simp only [groupAdv]; run; rw [er 1 (by decide)]
  · simp only [groupAdv]; run; rw [er 2 (by decide)]

end VB64.Wasm
