import VB64.Arm32.DecodeMain

/-! # ARMv7 decode without padding

The loops are those of `decode`. Only the last one to three chars differ. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSectionVars false

namespace VB64.Arm32
open Instr

variable [A : Alphabet]

/-! ## The leftover chars -/

/-- What the code for the leftover chars does: it writes `w`, and adds an
    error unless `ok` holds. -/
structure RawStep (w : List Byte) (ok : Bool) (s s' : State) : Prop where
  mem : s'.mem = s.mem.write (s.r 0) w
  r0 : s'.r 0 = s.r 0 + BitVec.ofNat 32 w.length
  r3 : s'.r 3 = s.r 3
  err : errOf s' ↔ errOf s ∨ ok = false

/-- An error raised in lane 0 only. -/
theorem errOf_lane0 {s s' : State} {ok : Bool} (h0 : (s'.d 30 0).msb = ((s.d 30 0).msb || !ok))
    (hN : ∀ i : Fin 8, i.val ≠ 0 → s'.d 30 i = s.d 30 i) : errOf s' ↔ errOf s ∨ ok = false := by
  unfold errOf
  constructor
  · rintro ⟨i, h⟩
    by_cases hi : i.val = 0
    · obtain rfl : i = 0 := Fin.ext hi
      rw [h0, Bool.or_eq_true, Bool.not_eq_true'] at h
      exact h.imp (fun h => ⟨0, h⟩) id
    · exact Or.inl ⟨i, by rw [← hN i hi]; exact h⟩
  · rintro (⟨i, h⟩ | rfl)
    · by_cases hi : i.val = 0
      · obtain rfl : i = 0 := Fin.ext hi
        exact ⟨0, by rw [h0, h]; rfl⟩
      · exact ⟨i, by rw [hN i hi]; exact h⟩
    · exact ⟨0, by rw [h0]; simp⟩

/-- The state after loading: the chars in lane 0 of d0..d3, and `A` in the
    other lanes. -/
structure Loaded (c0 c1 c2 c3 : Byte) (s t : State) : Prop where
  d0 : t.d 0 0 = c0
  d1 : t.d 1 0 = c1
  d2 : t.d 2 0 = c2
  d3 : t.d 3 0 = c3
  lanes : LanesA t
  hi : ∀ r : DReg, 4 ≤ r.val → t.d r = s.d r
  mem : t.mem = s.mem
  r0 : t.r 0 = s.r 0
  r3 : t.r 3 = s.r 3

/-- The state after `decCompute`. -/
structure Computed (c0 c1 c2 c3 : Byte) (s u : State) : Prop where
  o4 : u.d 4 0 = (laneVal c0 <<< 2) ||| (laneVal c1 >>> 4)
  o5 : u.d 5 0 = (laneVal c1 <<< 4) ||| (laneVal c2 >>> 2)
  o6 : u.d 6 0 = (laneVal c2 <<< 6) ||| laneVal c3
  err0 : u.d 30 0 = s.d 30 0 ||| laneVal c0 ||| laneVal c1 ||| laneVal c2 ||| laneVal c3
  rest : ∀ i : Fin 8, i.val ≠ 0 → u.d 5 i = 0 ∧ u.d 6 i = 0 ∧ u.d 30 i = s.d 30 i
  mem : u.mem = s.mem
  r0 : u.r 0 = s.r 0
  r3 : u.r 3 = s.r 3

theorem Loaded.compute {c0 c1 c2 c3 : Byte} {s t : State} (h : Loaded c0 c1 c2 c3 s t) (hR : DecRegs s) :
    Computed c0 c1 c2 c3 s (isa.runBlock decCompute t) := by
  have hl := decC_lane t (decRegs_of (fun r h1 _ => h.hi r (by omega)) hR)
  have h0 := hl 0
  rw [h.d0, h.d1, h.d2, h.d3, h.hi 30 (by decide)] at h0
  refine ⟨h0.o4, h0.o5, h0.o6, h0.err, fun i hi => ?_, ?_, ?_, ?_⟩
  · obtain ⟨a0, a1, a2, a3⟩ := h.lanes i hi
    have hi := hl i
    rw [a0, a1, a2, a3, h.hi 30 (by decide)] at hi
    exact ⟨by rw [hi.o5, laneVal_A]; rfl, by rw [hi.o6, laneVal_A]; rfl, by rw [hi.err, laneVal_A]; simp⟩
  · rw [decC_mem, h.mem]
  · rw [decC_r, h.r0]
  · rw [decC_r, h.r3]

def twoLoad : List Instr := [vmovi 2 65, vmovi 3 65, vldl 2 0 1]
def threeLoad : List Instr := [vmovi 3 65, vldl 3 0 1]
def twoFin : List Instr := [vtst 31 5 5, vorr 30 30 31, vstl 1 4 0]
def threeFin : List Instr := [vtst 31 6 6, vorr 30 30 31, vstl 2 4 0]

theorem decTwo_split : decTwo = twoLoad ++ decCompute ++ twoFin := rfl
theorem decThree_split : decThree = threeLoad ++ decCompute ++ threeFin := rfl

theorem two_load (s : State) (hA : LanesA s) : Loaded (mc s 0) (mc s 1) 65 65 s (isa.runBlock twoLoad s) := by
  refine ⟨?_, ?_, ?_, ?_, fun i hi => ?_, fun r h => ?_, mem_block (by decide) s, r_block 0 (by decide) s,
    r_block 3 (by decide) s⟩
  · simp only [twoLoad]; lsimp; simp [mc]
  · simp only [twoLoad]; lsimp
  · simp only [twoLoad]; lsimp
  · simp only [twoLoad]; lsimp
  · obtain ⟨a0, a1, -, -⟩ := hA i hi
    have hi' : i ≠ 0 := fun h => hi (congrArg Fin.val h)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [twoLoad] <;> lsimp <;> simp [hi', a0, a1]
  · apply d_block_set [0, 1, 2, 3] (by decide) s r
    intro hm; simp at hm; rcases hm with rfl | rfl | rfl | rfl <;> revert h <;> decide

theorem three_load (s : State) (hA : LanesA s) :
    Loaded (mc s 0) (mc s 1) (mc s 2) 65 s (isa.runBlock threeLoad s) := by
  refine ⟨?_, ?_, ?_, ?_, fun i hi => ?_, fun r h => ?_, mem_block (by decide) s, r_block 0 (by decide) s,
    r_block 3 (by decide) s⟩
  · simp only [threeLoad]; lsimp; simp [mc]
  · simp only [threeLoad]; lsimp
  · simp only [threeLoad]; lsimp
  · simp only [threeLoad]; lsimp
  · obtain ⟨a0, a1, a2, -⟩ := hA i hi
    have hi' : i ≠ 0 := fun h => hi (congrArg Fin.val h)
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [threeLoad] <;> lsimp <;> simp [hi', a0, a1, a2]
  · apply d_block_set [0, 1, 2, 3] (by decide) s r
    intro hm; simp at hm; rcases hm with rfl | rfl | rfl | rfl <;> revert h <;> decide

section
variable (t : State)

theorem twoFin_mem : (isa.runBlock twoFin t).mem = t.mem.write (t.r 0) [t.d 4 0] := by
  simp only [twoFin, Isa.runBlock, isa, step, stL, setR_mem, List.ofFn_succ, List.ofFn_zero]; rfl
theorem twoFin_r0 : (isa.runBlock twoFin t).r 0 = t.r 0 + 1 := by simp only [twoFin]; lsimp
theorem twoFin_d30 : (isa.runBlock twoFin t).d 30 = fun i => t.d 30 i ||| mask (t.d 5 i != 0) := by
  funext i; simp only [twoFin]; lsimp

theorem threeFin_mem : (isa.runBlock threeFin t).mem = t.mem.write (t.r 0) [t.d 4 0, t.d 5 0] := by
  simp only [threeFin, Isa.runBlock, isa, step, stL, setR_mem, List.ofFn_succ, List.ofFn_zero]; rfl
theorem threeFin_r0 : (isa.runBlock threeFin t).r 0 = t.r 0 + 2 := by simp only [threeFin]; lsimp
theorem threeFin_d30 : (isa.runBlock threeFin t).d 30 = fun i => t.d 30 i ||| mask (t.d 6 i != 0) := by
  funext i; simp only [threeFin]; lsimp
end

/-- The bytes stored for two and three chars. -/
def twoOut (c0 c1 : Byte) : List Byte := [(laneVal c0 <<< 2) ||| (laneVal c1 >>> 4)]
def threeOut (c0 c1 c2 : Byte) : List Byte :=
  [(laneVal c0 <<< 2) ||| (laneVal c1 >>> 4), (laneVal c1 <<< 4) ||| (laneVal c2 >>> 2)]

def twoOk (c0 c1 : Byte) : Bool := qok c0 && qok c1 && decide ((qval c1).extractLsb' 0 4 = 0)
def threeOk (c0 c1 c2 : Byte) : Bool :=
  qok c0 && qok c1 && qok c2 && decide ((qval c2).extractLsb' 0 2 = 0)

theorem twoOut_ok {c0 c1 : Byte} (h : twoOk c0 c1 = true) : twoOut c0 c1 = two c0 c1 := by
  simp only [twoOk, Bool.and_eq_true] at h
  simp only [twoOut, two, quadBytes, qval_pad, bytesOf, List.take, laneVal_ok _ h.1.1, laneVal_ok _ h.1.2,
    List.cons.injEq, and_true]
  bv_decide

theorem threeOut_ok {c0 c1 c2 : Byte} (h : threeOk c0 c1 c2 = true) : threeOut c0 c1 c2 = three c0 c1 c2 := by
  simp only [threeOk, Bool.and_eq_true] at h
  simp only [threeOut, three, quadBytes, qval_pad, bytesOf, List.take, laneVal_ok _ h.1.1.1,
    laneVal_ok _ h.1.1.2, laneVal_ok _ h.1.2, List.cons.injEq, and_true]
  refine ⟨?_, ?_⟩ <;> bv_decide

theorem mask_msb (b : Bool) : (mask b).msb = b := by cases b <;> rfl

/-- The unused bits are the whole of the next output byte. -/
theorem two_low (v : BitVec 6) : ((v.setWidth 8 <<< 4 : Byte) != 0) = !decide (v.extractLsb' 0 4 = 0) := by
  revert v; decide
theorem three_low (v : BitVec 6) : ((v.setWidth 8 <<< 6 : Byte) != 0) = !decide (v.extractLsb' 0 2 = 0) := by
  revert v; decide

theorem two_of {c0 c1 : Byte} {s u : State} (h : Computed c0 c1 65 65 s u) :
    RawStep (twoOut c0 c1) (twoOk c0 c1) s (isa.runBlock twoFin u) := by
  refine ⟨by rw [twoFin_mem, h.mem, h.r0, h.o4]; rfl, by rw [twoFin_r0, h.r0]; rfl,
    by rw [r_block 3 (by decide), h.r3], errOf_lane0 ?_ fun i hi => ?_⟩
  · simp only [twoFin_d30, h.err0, h.o5, laneVal_A, BitVec.msb_or, mask_msb, laneVal_msb, twoOk]
    cases q0 : qok c0 <;> cases q1 : qok c1 <;> simp
    have := two_low (qval c1); simp at this
    rw [laneVal_ok _ q1, this]
  · obtain ⟨a5, -, a30⟩ := h.rest i hi
    simp only [twoFin_d30, a5, a30]; simp [mask]

theorem three_of {c0 c1 c2 : Byte} {s u : State} (h : Computed c0 c1 c2 65 s u) :
    RawStep (threeOut c0 c1 c2) (threeOk c0 c1 c2) s (isa.runBlock threeFin u) := by
  refine ⟨by rw [threeFin_mem, h.mem, h.r0, h.o4, h.o5]; rfl, by rw [threeFin_r0, h.r0]; rfl,
    by rw [r_block 3 (by decide), h.r3], errOf_lane0 ?_ fun i hi => ?_⟩
  · simp only [threeFin_d30, h.err0, h.o6, laneVal_A, BitVec.msb_or, mask_msb, laneVal_msb, threeOk]
    cases q0 : qok c0 <;> cases q1 : qok c1 <;> cases q2 : qok c2 <;> simp
    have := three_low (qval c2); simp at this
    rw [laneVal_ok _ q2, this]
  · obtain ⟨-, a6, a30⟩ := h.rest i hi
    simp only [threeFin_d30, a6, a30]; simp [mask]

theorem two_step (s : State) (hR : DecRegs s) (hA : LanesA s) :
    RawStep (twoOut (mc s 0) (mc s 1)) (twoOk (mc s 0) (mc s 1)) s (isa.runBlock decTwo s) := by
  rw [decTwo_split, Isa.runBlock_append, Isa.runBlock_append]
  exact two_of ((two_load s hA).compute hR)

theorem three_step (s : State) (hR : DecRegs s) (hA : LanesA s) :
    RawStep (threeOut (mc s 0) (mc s 1) (mc s 2)) (threeOk (mc s 0) (mc s 1) (mc s 2)) s
      (isa.runBlock decThree s) := by
  rw [decThree_split, Isa.runBlock_append, Isa.runBlock_append]
  exact three_of ((three_load s hA).compute hR)

theorem one_step (s : State) : RawStep [] false s (isa.runBlock [vmovi 30 255] s) :=
  ⟨by simp [Isa.runBlock, isa, step, State.setD, Mem32.write_nil], by simp [Isa.runBlock, isa, step, State.setD],
   rfl, iff_of_true ⟨0, by simp [Isa.runBlock, isa, step, State.setD]; decide⟩ (Or.inr rfl)⟩

theorem zero_step (s : State) : RawStep [] true s (isa.runBlock [] s) :=
  ⟨by simp [Isa.runBlock, Mem32.write_nil], by simp [Isa.runBlock], rfl, by simp [Isa.runBlock]⟩

/-! ## Finishing -/

theorem noPads (s : State) : (isa.runBlock decNoPads s).r = s.r ∧ (isa.runBlock decNoPads s).mem = s.mem ∧
    (isa.runBlock decNoPads s).d 30 = s.d 30 ∧ (isa.runBlock decNoPads s).d 16 = (fun _ => 0) ∧
    (isa.runBlock decNoPads s).d 17 = (fun _ => 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [Isa.runBlock, isa, step, State.setD, decNoPads]

theorem raw_finish {s₀ s s' : State} {j : Nat} {W t w out : List Byte} {ok : Bool} (hp : DecPre false s₀)
    (hI : DecInv 0 s₀ j W s) (hj : j + t.length = (s₀.r 2).toNat) (ht : t.length < 4)
    (hr : s.mem.read (s.r 1) t.length = t) (hd : VB64.decodeRaw t = if ok then some out else none)
    (hw : ok = true → w = out) (hl : w.length = t.length - 1) (hS : RawStep w ok s s') :
    FinalPre false s₀ (isa.runBlock decNoPads s') := by
  have hn := (s₀.r 2).isLt
  have hm := hI.mod4
  have hcap : decCap false (s₀.r 2).toNat = (s₀.r 2).toNat / 4 * 3 + ((s₀.r 2).toNat % 4 - 1) := rfl
  have hrd := dec_read hp hI (c := t.length) (by omega)
  rw [hr, List.take_of_length_le (by simp; omega)] at hrd
  have hsplit : inp s₀ = (inp s₀).take j ++ t := by
    conv => lhs; rw [← List.take_append_drop j (inp s₀), ← hrd]
  have hdec := decodeRaw_split ((inp s₀).take j) t (by simp; omega)
  rw [← hsplit, hd] at hdec
  obtain ⟨nr, nm, n30, n16, n17⟩ := noPads s'
  have herr : errOf (isa.runBlock decNoPads s') ↔ errOf s ∨ ok = false := by
    rw [← hS.err]; unfold errOf; rw [n30]
  refine ⟨W ++ w, ?_, ?_, ?_, ?_⟩
  · rw [List.length_append, hI.wlen]; omega
  · rw [nm, hS.mem, hI.r0, hI.mem, ← hI.wlen, Mem32.write_append]
    rw [hI.wlen]; have := hp.dst; omega
  · rw [nr, hS.r3, hI.r3]
  · rw [show dec false (inp s₀) = VB64.decodeRaw (inp s₀) from rfl, hdec]
    cases hall : ((inp s₀).take j).all qok
    · simp only [ite_false, Bool.false_eq_true]
      exact herr.mpr (Or.inl (hI.err.mpr hall))
    · simp only [ite_true]
      have hok : ¬errOf s := fun h => by have := hI.err.mp h; simp [hall] at this
      cases ok
      · simp only [Bool.false_eq_true, ite_false, Option.map_none]
        exact herr.mpr (Or.inr rfl)
      · simp only [ite_true, Option.map_some]
        obtain rfl := hw rfl
        refine ⟨by rw [hI.wok hall]; exact List.prefix_refl _, fun h => ?_, ?_⟩
        · rcases herr.mp h with h | h
          · exact hok h
          · cases h
        · rw [n16, n17, nr, hS.r0, hS.r3, hI.r0, hI.r3, List.length_append, decodeBody_length, List.length_take,
            Nat.min_eq_left (by simp; omega), ← ofNat_add_ofNat32]
          generalize BitVec.ofNat 32 (j / 4 * 3) = a
          generalize BitVec.ofNat 32 w.length = b
          generalize s₀.r 0 = d
          bv_decide

theorem read3 (s : State) : s.mem.read (s.r 1) 3 = [mc s 0, mc s 1, mc s 2] := by
  simp [Mem32.read, List.ofFn_succ, mc]
theorem read2 (s : State) : s.mem.read (s.r 1) 2 = [mc s 0, mc s 1] := by
  simp [Mem32.read, List.ofFn_succ, mc]
theorem read1 (s : State) : s.mem.read (s.r 1) 1 = [mc s 0] := by
  simp [Mem32.read, List.ofFn_succ, mc]

/-- Functional correctness of the unpadded decoders, `vb64url_decode_armv7_neon`
    with the URL-safe alphabet. The contract is that of `decodeArmv7_correct`,
    but the capacity is now exactly the length that valid input decodes to. -/
theorem decodeRawArmv7_correct (s₀ : State) (hp : DecPre false s₀) :
    isa.Terminates decodeRaw s₀ (fun s' =>
      ∃ W : List Byte, W.length ≤ decCap false (s₀.r 2).toNat ∧ s'.mem = s₀.mem.write (s₀.r 0) W ∧
        match VB64.decodeRaw (s₀.mem.read (s₀.r 1) (s₀.r 2).toNat) with
        | some out => out <+: W ∧ s'.r 0 = BitVec.ofNat 32 out.length
        | none => s'.r 0 = BitVec.allOnes 32) := by
  have hn := (s₀.r 2).isLt
  apply Isa.seq_rule (fun s => FinalPre false s₀ (isa.runBlock decNoPads s)) _
    (fun s h => Isa.block_rule (by rw [Isa.runBlock_append]; exact final_ok h))
  apply Isa.seq_rule (fun s => s = isa.runBlock decSetup s₀) (Isa.block_rule rfl)
  rintro s rfl
  apply Isa.seq_rule (fun s => DecInv 0 s₀ 0 [] s) (Isa.block_rule (dec_setup s₀ (Nat.zero_le _)))
  intro s₁ h₁
  apply Isa.seq_rule (fun s => ∃ j W, DecInv 0 s₀ j W s)
  · refine (Isa.while_rule (fun k s => ∃ W, DecInv 0 s₀ (32 * k) W s) ((s₀.r 2).toNat + 1) ?_ ?_ 0 s₁
      ⟨[], by simpa using h₁⟩).mono ?_
    · rintro k s ⟨W, hI⟩ ht
      rw [test_geu (by omega) (by omega) hI.r2] at ht; simp at ht; have := hI.le; omega
    · rintro k s ⟨W, hI⟩ ht
      rw [test_geu (by omega) (by omega) hI.r2] at ht; simp at ht
      apply Isa.block_rule
      have := neon_advance hp hI (by have := hI.le; omega) (neon_dstep s hI.regs)
      rw [show 32 * k + 32 = 32 * (k + 1) by omega] at this
      exact ⟨_, this⟩
    · rintro s ⟨k, ⟨W, hk⟩, _⟩; exact ⟨_, _, hk⟩
  rintro s ⟨j, W, hI⟩
  apply Isa.seq_rule (fun s => DecInv 0 s₀ j W s ∧ LanesA s) (Isa.block_rule (laneSetup_inv hI))
  rintro s ⟨hI, hA⟩
  apply Isa.seq_rule (fun s => ∃ j W, (DecInv 0 s₀ j W s ∧ LanesA s) ∧ (s₀.r 2).toNat - j < 4)
  · refine (Isa.while_rule (fun k s => ∃ W, DecInv 0 s₀ (j + 4 * k) W s ∧ LanesA s)
      ((s₀.r 2).toNat + 1) ?_ ?_ 0 s ⟨W, by simpa using hI, hA⟩).mono ?_
    · rintro k s ⟨W, hI, -⟩ ht
      rw [test_geu (by omega) (by omega) hI.r2] at ht; simp at ht; have := hI.le; omega
    · rintro k s ⟨W, hI, hA⟩ ht
      rw [test_geu (by omega) (by omega) hI.r2] at ht; simp at ht
      apply Isa.block_rule
      have hS := lane_dstep s hI.regs hA
      have := lane_advance hp hI (by have := hI.le; omega) hS
      rw [show j + 4 * k + 4 = j + 4 * (k + 1) by omega] at this
      exact ⟨_, this, hS.lanes⟩
    · rintro s ⟨k, ⟨W, hk, hA⟩, ht⟩
      refine ⟨_, _, ⟨hk, hA⟩, ?_⟩
      rw [test_geu (by omega) (by have := hk.le; omega) hk.r2] at ht; simp at ht; exact ht
  rintro s ⟨j, W, ⟨hI, hA⟩, hlt⟩
  have hle := hI.le
  apply Isa.ite_rule <;> intro h3 <;> rw [test_eqi (by omega) (by omega) hI.r2] at h3 <;> simp at h3
  · apply Isa.block_rule
    exact raw_finish (t := [mc s 0, mc s 1, mc s 2]) hp hI (by simp; omega) (by simp) (read3 s)
      (decodeRaw_three_eq _ _ _) threeOut_ok (by simp [threeOut]) (three_step s hI.regs hA)
  apply Isa.ite_rule <;> intro h2 <;> rw [test_eqi (by omega) (by omega) hI.r2] at h2 <;> simp at h2
  · apply Isa.block_rule
    exact raw_finish (t := [mc s 0, mc s 1]) hp hI (by simp; omega) (by simp) (read2 s)
      (decodeRaw_two_eq _ _) twoOut_ok (by simp [twoOut]) (two_step s hI.regs hA)
  apply Isa.ite_rule <;> intro h1 <;> rw [test_eqi (by omega) (by omega) hI.r2] at h1 <;> simp at h1
  · apply Isa.block_rule
    exact raw_finish (t := [mc s 0]) (out := []) hp hI (by simp; omega) (by simp) (read1 s) rfl (fun _ => rfl) rfl
      (one_step s)
  · apply Isa.block_rule
    exact raw_finish (t := []) (out := []) hp hI (by simp; omega) (by simp) (by simp [Mem32.read]) rfl
      (fun _ => rfl) rfl (zero_step s)

end VB64.Arm32
