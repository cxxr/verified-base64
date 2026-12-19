import VB64.Arm32.EncodeProof

/-! # ARMv7 encode: the whole function -/

set_option linter.unusedSimpArgs false

set_option linter.unusedSectionVars false

namespace VB64.Arm32

variable [A : Alphabet]
open Instr

/-- Caller obligations: buffers do not wrap around the address space and the
    output does not overlap the input. -/
structure EncPre (pad : Bool) (s : State) : Prop where
  src : (s.r 1).toNat + (s.r 2).toNat < 2 ^ 32
  dst : (s.r 0).toNat + encCap pad (s.r 2).toNat < 2 ^ 32
  disj : (s.r 0).toNat + encCap pad (s.r 2).toNat ≤ (s.r 1).toNat ∨
         (s.r 1).toNat + (s.r 2).toNat ≤ (s.r 0).toNat

structure EncInv (s₀ : State) (j : Nat) (s : State) : Prop where
  regs : EncRegs s
  mod3 : j % 3 = 0
  le : j ≤ (s₀.r 2).toNat
  r0 : s.r 0 = s₀.r 0 + BitVec.ofNat 32 (j / 3 * 4)
  r1 : s.r 1 = s₀.r 1 + BitVec.ofNat 32 j
  r2 : s.r 2 = BitVec.ofNat 32 ((s₀.r 2).toNat - j)
  r3 : s.r 3 = s₀.r 0
  mem : s.mem = s₀.mem.write (s₀.r 0) (VB64.encode ((s₀.mem.read (s₀.r 1) (s₀.r 2).toNat).take j))

theorem enc_read {pad : Bool} {s₀ s : State} {j c : Nat} (hp : EncPre pad s₀) (hI : EncInv s₀ j s)
    (hc : j + c ≤ (s₀.r 2).toNat) :
    s.mem.read (s.r 1) c = ((s₀.mem.read (s₀.r 1) (s₀.r 2).toNat).drop j).take c := by
  have hlen : (VB64.encode ((s₀.mem.read (s₀.r 1) (s₀.r 2).toNat).take j)).length = j / 3 * 4 := by
    rw [encode_length]; simp; have := hI.mod3; have := hI.le; omega
  rw [hI.mem, hI.r1, Mem32.read_write_disjoint, Mem32.read_sub _ _ _ _ _ hc]
  · rw [toNat_add_of_lt32 (by have := hp.src; omega)]; have := hp.src; omega
  · have := hp.dst; have := encCap_ge pad (s₀.r 2).toNat; rw [hlen]; omega
  · rw [toNat_add_of_lt32 (by have := hp.src; omega), hlen]
    have := hp.disj; have := encCap_ge pad (s₀.r 2).toNat; omega

theorem enc_advance {pad : Bool} {s₀ s s' : State} {j c : Nat} (hp : EncPre pad s₀) (hI : EncInv s₀ j s)
    (hc3 : c % 3 = 0) (hc : j + c ≤ (s₀.r 2).toNat) (hS : EncStep c s s') :
    EncInv s₀ (j + c) s' := by
  have hn := (s₀.r 2).isLt
  have hlen : (VB64.encode ((s₀.mem.read (s₀.r 1) (s₀.r 2).toNat).take j)).length = j / 3 * 4 := by
    rw [encode_length]; simp; have := hI.mod3; have := hI.le; omega
  refine ⟨encRegs_of_frame hS.frame hI.regs, by have := hI.mod3; omega, hc, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hS.r0, hI.r0, BitVec.add_assoc, ofNat_add_ofNat32]; congr 2; have := hI.mod3; omega
  · rw [hS.r1, hI.r1, BitVec.add_assoc, ofNat_add_ofNat32]
  · rw [hS.r2, hI.r2, ofNat_sub_ofNat32 _ _ (by omega) (by omega)]; congr 1; omega
  · rw [encFrame_r3 hS.frame, hI.r3]
  · rw [hS.mem, enc_read hp hI hc, hI.r0]
    conv => lhs; rw [hI.mem]
    rw [← hlen, Mem32.write_append, ← encode_append _ _ (by simp; have := hI.mod3; have := hI.le; omega),
      ← List.take_add]
    have := hp.dst; have := encCap_ge pad (s₀.r 2).toNat; rw [encode_length, encode_length]; simp
    have := hI.mod3; have := hI.le; omega


theorem enc_tail {pad : Bool} {s₀ s s' : State} {j r : Nat} (hp : EncPre pad s₀) (hI : EncInv s₀ j s)
    (hr : j + r = (s₀.r 2).toNat) (hS : TailStep pad r s s') :
    s'.mem = s₀.mem.write (s₀.r 0) (enc pad (s₀.mem.read (s₀.r 1) (s₀.r 2).toNat)) ∧
    s'.r 0 = s₀.r 0 + BitVec.ofNat 32 (encCap pad (s₀.r 2).toNat) ∧ s'.r 3 = s₀.r 0 := by
  have hlen : (VB64.encode ((s₀.mem.read (s₀.r 1) (s₀.r 2).toNat).take j)).length = j / 3 * 4 := by
    rw [encode_length]; simp; have := hI.mod3; have := hI.le; omega
  have hcap := encCap_add pad j r hI.mod3
  rw [hr] at hcap
  refine ⟨?_, ?_, ?_⟩
  · rw [hS.mem, enc_read hp hI (by omega), hI.r0]
    conv => lhs; rw [hI.mem]
    rw [← hlen, Mem32.write_append, ← enc_append _ _ _ (by simp; have := hI.mod3; have := hI.le; omega),
      ← List.take_add, show j + r = (s₀.r 2).toNat from hr, List.take_of_length_le (by simp)]
    · have := hp.dst
      rw [hlen, enc_length]; simp only [List.length_take, List.length_drop, Mem32.read_length]
      rw [show min r ((s₀.r 2).toNat - j) = r by omega]; omega
  · rw [hS.r0, hI.r0, BitVec.add_assoc, ofNat_add_ofNat32, hcap]
  · rw [encFrame_r3 hS.frame, hI.r3]

theorem enc_setup (s₀ : State) : EncInv s₀ 0 (isa.runBlock encSetup s₀) := by
  have hR : EncRegs (isa.runBlock encSetup s₀) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Isa.runBlock, isa, step, State.setR, State.setD, State.setDs, dAdd, List.ofFn_succ, encSetup, aT]
  refine ⟨hR, rfl, by omega, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Isa.runBlock, isa, step, State.setR, State.setD, encSetup, Mem32.write_nil, VB64.encode]

/-- Functional correctness of the encoders: they terminate, return the
    encoded length in r0, and memory afterwards is the initial memory with
    exactly the spec's encoding written at dst. -/
theorem encodeWithArmv7_correct (pad : Bool) (s₀ : State) (hp : EncPre pad s₀) :
    isa.Terminates (encodeWith pad) s₀ (fun s' =>
      s'.r 0 = BitVec.ofNat 32 (encCap pad (s₀.r 2).toNat) ∧
      s'.mem = s₀.mem.write (s₀.r 0) (enc pad (s₀.mem.read (s₀.r 1) (s₀.r 2).toNat))) := by
  have hn := (s₀.r 2).isLt
  let Done := fun s : State =>
    s.mem = s₀.mem.write (s₀.r 0) (enc pad (s₀.mem.read (s₀.r 1) (s₀.r 2).toNat)) ∧
    s.r 0 = s₀.r 0 + BitVec.ofNat 32 (encCap pad (s₀.r 2).toNat) ∧ s.r 3 = s₀.r 0
  apply Isa.seq_rule Done
  · apply Isa.seq_rule (EncInv s₀ 0) (Isa.block_rule (enc_setup s₀))
    intro s₁ h₁
    apply Isa.seq_rule (fun s => ∃ j, EncInv s₀ j s)
    · refine (Isa.while_rule (fun k s => EncInv s₀ (24 * k) s) ((s₀.r 2).toNat + 1) ?_ ?_ 0 s₁
        (by simpa using h₁)).mono ?_
      · intro k s hI ht
        rw [test_geu (by omega) (by omega) hI.r2] at ht; simp at ht; have := hI.le; omega
      · intro k s hI ht
        rw [test_geu (by omega) (by omega) hI.r2] at ht; simp at ht
        apply Isa.block_rule
        have := enc_advance hp hI (by omega) (by have := hI.le; omega) (neon_step s hI.regs)
        rwa [show 24 * (k + 1) = 24 * k + 24 by omega]
      · intro s ⟨k, hk, _⟩; exact ⟨_, hk⟩
    · intro s ⟨j, hI⟩
      apply Isa.seq_rule (fun s => ∃ j, EncInv s₀ j s ∧ (s₀.r 2).toNat - j < 3)
      · refine (Isa.while_rule (fun k s => EncInv s₀ (j + 3 * k) s) ((s₀.r 2).toNat + 1) ?_ ?_ 0 s
          (by simpa using hI)).mono ?_
        · intro k s hI ht
          rw [test_geu (by omega) (by omega) hI.r2] at ht; simp at ht; have := hI.le; omega
        · intro k s hI ht
          rw [test_geu (by omega) (by omega) hI.r2] at ht; simp at ht
          apply Isa.block_rule
          have := enc_advance hp hI (by omega) (by have := hI.le; omega) (lane_step s hI.regs)
          rwa [show j + 3 * (k + 1) = j + 3 * k + 3 by omega]
        · intro s ⟨k, hk, ht⟩
          refine ⟨_, hk, ?_⟩
          rw [test_geu (by omega) (by have := hk.le; omega) hk.r2] at ht; simp at ht; exact ht
      · intro s ⟨j, hI, hlt⟩
        have hle := hI.le
        apply Isa.ite_rule
        · intro ht
          rw [test_eqi (by omega) (by omega) hI.r2] at ht; simp at ht
          apply Isa.block_rule
          exact enc_tail hp hI (by omega) (tail_step pad 1 (by simp) s hI.regs)
        · intro hf
          rw [test_eqi (by omega) (by omega) hI.r2] at hf; simp at hf
          apply Isa.ite_rule
          · intro ht
            rw [test_eqi (by omega) (by omega) hI.r2] at ht; simp at ht
            apply Isa.block_rule
            exact enc_tail hp hI (by omega) (tail_step pad 2 (by simp) s hI.regs)
          · intro hf2
            rw [test_eqi (by omega) (by omega) hI.r2] at hf2; simp at hf2
            apply Isa.block_rule
            have hj : j = (s₀.r 2).toNat := by omega
            refine ⟨?_, ?_, hI.r3⟩
            · show s.mem = _
              rw [hI.mem, hj, List.take_of_length_le (by simp),
                enc_full _ _ (by simp; have := hI.mod3; omega)]
            · show s.r 0 = _
              have := encCap_add pad j 0 hI.mod3
              rw [Nat.add_zero, show encCap pad 0 = 0 by cases pad <;> rfl, Nat.add_zero] at this
              rw [hI.r0, ← hj, this]
  · intro s ⟨hm, h0, h3⟩
    apply Isa.block_rule
    simp only [encodeFinal, Isa.runBlock, isa, step, State.setR]
    refine ⟨?_, hm⟩
    simp only [h0, h3, ite_true, show (3 : CReg) ≠ 0 by decide, ite_false]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_add]; omega

/-- `vb64_encode_armv7_neon`, with the standard alphabet. -/
theorem encodeArmv7_correct (s₀ : State) (hp : EncPre true s₀) :
    isa.Terminates encode s₀ (fun s' =>
      s'.r 0 = BitVec.ofNat 32 (encCap true (s₀.r 2).toNat) ∧
      s'.mem = s₀.mem.write (s₀.r 0) (VB64.encode (s₀.mem.read (s₀.r 1) (s₀.r 2).toNat))) :=
  encodeWithArmv7_correct true s₀ hp

/-- `vb64url_encode_armv7_neon`, with the URL-safe alphabet. -/
theorem encodeRawArmv7_correct (s₀ : State) (hp : EncPre false s₀) :
    isa.Terminates encodeRaw s₀ (fun s' =>
      s'.r 0 = BitVec.ofNat 32 (encCap false (s₀.r 2).toNat) ∧
      s'.mem = s₀.mem.write (s₀.r 0) (VB64.encodeRaw (s₀.mem.read (s₀.r 1) (s₀.r 2).toNat))) :=
  encodeWithArmv7_correct false s₀ hp

end VB64.Arm32
