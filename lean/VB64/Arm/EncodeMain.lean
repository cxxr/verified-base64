import VB64.Arm.EncodeProof

/-! # AArch64 encode: the whole function -/

set_option linter.unusedSectionVars false

namespace VB64.Arm

variable [A : Alphabet]
open Instr

/-- Caller obligations: buffers do not wrap around the address space and the
    output does not overlap the input. -/
structure EncPre (pad : Bool) (s : State) : Prop where
  src : (s.x 1).toNat + (s.x 2).toNat < 2 ^ 64
  dst : (s.x 0).toNat + encCap pad (s.x 2).toNat < 2 ^ 64
  disj : (s.x 0).toNat + encCap pad (s.x 2).toNat ≤ (s.x 1).toNat ∨
         (s.x 1).toNat + (s.x 2).toNat ≤ (s.x 0).toNat

structure EncInv (s₀ : State) (j : Nat) (s : State) : Prop where
  regs : EncRegs s
  mod3 : j % 3 = 0
  le : j ≤ (s₀.x 2).toNat
  x0 : s.x 0 = s₀.x 0 + BitVec.ofNat 64 (j / 3 * 4)
  x1 : s.x 1 = s₀.x 1 + BitVec.ofNat 64 j
  x2 : s.x 2 = BitVec.ofNat 64 ((s₀.x 2).toNat - j)
  x3 : s.x 3 = s₀.x 0
  mem : s.mem = s₀.mem.write (s₀.x 0) (VB64.encode ((s₀.mem.read (s₀.x 1) (s₀.x 2).toNat).take j))

theorem ofNat_add_ofNat (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp

theorem ofNat_sub_ofNat (a b : Nat) (h : b ≤ a) (_ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega

theorem encFrame_x3 {s s' : State} (h : encFrame s' = encFrame s) : s'.x 3 = s.x 3 := by
  simp only [encFrame, Prod.mk.injEq] at h; exact h.2.2

theorem enc_read {pad : Bool} {s₀ s : State} {j c : Nat} (hp : EncPre pad s₀) (hI : EncInv s₀ j s)
    (hc : j + c ≤ (s₀.x 2).toNat) :
    s.mem.read (s.x 1) c = ((s₀.mem.read (s₀.x 1) (s₀.x 2).toNat).drop j).take c := by
  have hlen : (VB64.encode ((s₀.mem.read (s₀.x 1) (s₀.x 2).toNat).take j)).length = j / 3 * 4 := by
    rw [encode_length]; simp; have := hI.mod3; have := hI.le; omega
  rw [hI.mem, hI.x1, Mem.read_write_disjoint, Mem.read_sub _ _ _ _ _ hc]
  · rw [toNat_add_of_lt (by have := hp.src; omega)]; have := hp.src; omega
  · have := hp.dst; have := encCap_ge pad (s₀.x 2).toNat; rw [hlen]; omega
  · rw [toNat_add_of_lt (by have := hp.src; omega), hlen]
    have := hp.disj; have := encCap_ge pad (s₀.x 2).toNat; omega

theorem enc_advance {pad : Bool} {s₀ s s' : State} {j c : Nat} (hp : EncPre pad s₀) (hI : EncInv s₀ j s)
    (hc3 : c % 3 = 0) (hc : j + c ≤ (s₀.x 2).toNat) (hS : EncStep c s s') :
    EncInv s₀ (j + c) s' := by
  have hn := (s₀.x 2).isLt
  have hlen : (VB64.encode ((s₀.mem.read (s₀.x 1) (s₀.x 2).toNat).take j)).length = j / 3 * 4 := by
    rw [encode_length]; simp; have := hI.mod3; have := hI.le; omega
  refine ⟨encRegs_of_frame hS.frame hI.regs, by have := hI.mod3; omega, hc, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hS.x0, hI.x0, BitVec.add_assoc, ofNat_add_ofNat]; congr 2; have := hI.mod3; omega
  · rw [hS.x1, hI.x1, BitVec.add_assoc, ofNat_add_ofNat]
  · rw [hS.x2, hI.x2, ofNat_sub_ofNat _ _ (by omega) (by omega)]; congr 1; omega
  · rw [encFrame_x3 hS.frame, hI.x3]
  · rw [hS.mem, enc_read hp hI hc, hI.x0]
    conv => lhs; rw [hI.mem]
    rw [← hlen, Mem.write_append, ← encode_append _ _ (by simp; have := hI.mod3; have := hI.le; omega),
      ← List.take_add]
    have := hp.dst; have := encCap_ge pad (s₀.x 2).toNat; rw [encode_length, encode_length]; simp
    have := hI.mod3; have := hI.le; omega


theorem enc_tail {pad : Bool} {s₀ s s' : State} {j r : Nat} (hp : EncPre pad s₀) (hI : EncInv s₀ j s)
    (hr : j + r = (s₀.x 2).toNat) (hS : TailStep pad r s s') :
    s'.mem = s₀.mem.write (s₀.x 0) (enc pad (s₀.mem.read (s₀.x 1) (s₀.x 2).toNat)) ∧
    s'.x 0 = s₀.x 0 + BitVec.ofNat 64 (encCap pad (s₀.x 2).toNat) ∧ s'.x 3 = s₀.x 0 := by
  have hlen : (VB64.encode ((s₀.mem.read (s₀.x 1) (s₀.x 2).toNat).take j)).length = j / 3 * 4 := by
    rw [encode_length]; simp; have := hI.mod3; have := hI.le; omega
  have hcap := encCap_add pad j r hI.mod3
  rw [hr] at hcap
  refine ⟨?_, ?_, ?_⟩
  · rw [hS.mem, enc_read hp hI (by omega), hI.x0]
    conv => lhs; rw [hI.mem]
    rw [← hlen, Mem.write_append, ← enc_append _ _ _ (by simp; have := hI.mod3; have := hI.le; omega),
      ← List.take_add, show j + r = (s₀.x 2).toNat from hr, List.take_of_length_le (by simp)]
    · have := hp.dst
      rw [hlen, enc_length]; simp only [List.length_take, List.length_drop, Mem.read_length]
      rw [show min r ((s₀.x 2).toNat - j) = r by omega]; omega
  · rw [hS.x0, hI.x0, BitVec.add_assoc, ofNat_add_ofNat, hcap]
  · rw [encFrame_x3 hS.frame, hI.x3]

theorem Mem.write_nil (m : Mem) (a : BitVec 64) : m.write a [] = m := by
  funext x; simp [Mem.write]

macro "blk" : tactic => `(tactic|
  simp [Isa.runBlock, isa, step, ldN, stN, State.setX, State.setV, State.setVs, rAdd,
    List.ofFn_succ, lane, encSetup, alphaT, shufT])

theorem enc_setup (s₀ : State) : EncInv s₀ 0 (isa.runBlock encSetup s₀) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, by omega, ?_, ?_, ?_, ?_, ?_⟩ <;>
    try blk
  simp [Mem.write_nil, VB64.encode, Isa.runBlock, isa, step, encSetup, State.setX, State.setV, State.setVs]

omit A in
theorem test_geu {s : State} {k m : Nat} (hk : k < 2 ^ 64) (hm : m < 2 ^ 64)
    (h : s.x 2 = BitVec.ofNat 64 m) : isa.test (.geu 2 k) s = decide (k ≤ m) := by
  simp [isa, test, h, BitVec.le_def, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hm]

omit A in
theorem test_eqi {s : State} {k m : Nat} (hk : k < 2 ^ 64) (hm : m < 2 ^ 64)
    (h : s.x 2 = BitVec.ofNat 64 m) : isa.test (.eqi 2 k) s = decide (m = k) := by
  simp only [isa, test, h]
  by_cases e : m = k
  · subst e; simp
  · have : BitVec.ofNat 64 m ≠ BitVec.ofNat 64 k := fun h' => e (by
      have := congrArg BitVec.toNat h'; simpa [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hm] using this)
    simp [e, this]

/-- Functional correctness of the encoders: they terminate, return the
    encoded length in x0, and memory afterwards is the initial memory with
    exactly the spec's encoding written at dst. -/
theorem encodeWith_correct (pad : Bool) (s₀ : State) (hp : EncPre pad s₀) :
    isa.Terminates (encodeWith pad) s₀ (fun s' =>
      s'.x 0 = BitVec.ofNat 64 (encCap pad (s₀.x 2).toNat) ∧
      s'.mem = s₀.mem.write (s₀.x 0) (enc pad (s₀.mem.read (s₀.x 1) (s₀.x 2).toNat))) := by
  have hn := (s₀.x 2).isLt
  let Done := fun s : State =>
    s.mem = s₀.mem.write (s₀.x 0) (enc pad (s₀.mem.read (s₀.x 1) (s₀.x 2).toNat)) ∧
    s.x 0 = s₀.x 0 + BitVec.ofNat 64 (encCap pad (s₀.x 2).toNat) ∧ s.x 3 = s₀.x 0
  apply Isa.seq_rule Done
  · apply Isa.seq_rule (EncInv s₀ 0) (Isa.block_rule (enc_setup s₀))
    intro s₁ h₁
    apply Isa.seq_rule (fun s => ∃ j, EncInv s₀ j s)
    · refine (Isa.while_rule (fun k s => EncInv s₀ (48 * k) s) ((s₀.x 2).toNat + 1) ?_ ?_ 0 s₁
        (by simpa using h₁)).mono ?_
      · intro k s hI ht
        rw [test_geu (by omega) (by omega) hI.x2] at ht; simp at ht; have := hI.le; omega
      · intro k s hI ht
        rw [test_geu (by omega) (by omega) hI.x2] at ht; simp at ht
        apply Isa.block_rule
        have := enc_advance hp hI (by omega) (by have := hI.le; omega) (neon_step s hI.regs)
        rwa [show 48 * (k + 1) = 48 * k + 48 by omega]
      · intro s ⟨k, hk, _⟩; exact ⟨_, hk⟩
    · intro s ⟨j, hI⟩
      apply Isa.seq_rule (fun s => ∃ j, EncInv s₀ j s)
      · refine (Isa.while_rule (fun k s => EncInv s₀ (j + 12 * k) s) ((s₀.x 2).toNat + 1) ?_ ?_ 0 s
          (by simpa using hI)).mono ?_
        · intro k s hI ht
          rw [test_geu (by omega) (by omega) hI.x2] at ht; simp at ht; have := hI.le; omega
        · intro k s hI ht
          rw [test_geu (by omega) (by omega) hI.x2] at ht; simp at ht
          apply Isa.block_rule
          have := enc_advance hp hI (by omega) (by have := hI.le; omega) (vec12_step s hI.regs)
          rwa [show j + 12 * (k + 1) = j + 12 * k + 12 by omega]
        · intro s ⟨k, hk, _⟩; exact ⟨_, hk⟩
      intro s ⟨j, hI⟩
      apply Isa.seq_rule (fun s => ∃ j, EncInv s₀ j s ∧ (s₀.x 2).toNat - j < 3)
      · refine (Isa.while_rule (fun k s => EncInv s₀ (j + 3 * k) s) ((s₀.x 2).toNat + 1) ?_ ?_ 0 s
          (by simpa using hI)).mono ?_
        · intro k s hI ht
          rw [test_geu (by omega) (by omega) hI.x2] at ht; simp at ht; have := hI.le; omega
        · intro k s hI ht
          rw [test_geu (by omega) (by omega) hI.x2] at ht; simp at ht
          apply Isa.block_rule
          have := enc_advance hp hI (by omega) (by have := hI.le; omega) (scalar_step s hI.regs)
          rwa [show j + 3 * (k + 1) = j + 3 * k + 3 by omega]
        · intro s ⟨k, hk, ht⟩
          refine ⟨_, hk, ?_⟩
          rw [test_geu (by omega) (by have := hk.le; omega) hk.x2] at ht; simp at ht; exact ht
      · intro s ⟨j, hI, hlt⟩
        have hle := hI.le
        apply Isa.ite_rule
        · intro ht
          rw [test_eqi (by omega) (by omega) hI.x2] at ht; simp at ht
          apply Isa.block_rule
          exact enc_tail hp hI (by omega) (tail_step pad 1 (by simp) s hI.regs)
        · intro hf
          rw [test_eqi (by omega) (by omega) hI.x2] at hf; simp at hf
          apply Isa.ite_rule
          · intro ht
            rw [test_eqi (by omega) (by omega) hI.x2] at ht; simp at ht
            apply Isa.block_rule
            exact enc_tail hp hI (by omega) (tail_step pad 2 (by simp) s hI.regs)
          · intro hf2
            rw [test_eqi (by omega) (by omega) hI.x2] at hf2; simp at hf2
            apply Isa.block_rule
            have hj : j = (s₀.x 2).toNat := by omega
            refine ⟨?_, ?_, hI.x3⟩
            · show s.mem = _
              rw [hI.mem, hj, List.take_of_length_le (by simp),
                enc_full _ _ (by simp; have := hI.mod3; omega)]
            · show s.x 0 = _
              have := encCap_add pad j 0 hI.mod3
              rw [Nat.add_zero, show encCap pad 0 = 0 by cases pad <;> rfl, Nat.add_zero] at this
              rw [hI.x0, ← hj, this]
  · intro s ⟨hm, h0, h3⟩
    apply Isa.block_rule
    simp only [encodeFinal, Isa.runBlock, isa, step, State.setX]
    refine ⟨?_, hm⟩
    simp only [h0, h3, ite_true, show (3 : Reg) ≠ 0 by decide, ite_false]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_add]; omega

/-- `vb64_encode_neon`, with the standard alphabet. -/
theorem encode_correct (s₀ : State) (hp : EncPre true s₀) :
    isa.Terminates encode s₀ (fun s' =>
      s'.x 0 = BitVec.ofNat 64 (encCap true (s₀.x 2).toNat) ∧
      s'.mem = s₀.mem.write (s₀.x 0) (VB64.encode (s₀.mem.read (s₀.x 1) (s₀.x 2).toNat))) :=
  encodeWith_correct true s₀ hp

/-- `vb64url_encode_neon`, with the URL-safe alphabet. -/
theorem encodeRaw_correct (s₀ : State) (hp : EncPre false s₀) :
    isa.Terminates encodeRaw s₀ (fun s' =>
      s'.x 0 = BitVec.ofNat 64 (encCap false (s₀.x 2).toNat) ∧
      s'.mem = s₀.mem.write (s₀.x 0) (VB64.encodeRaw (s₀.mem.read (s₀.x 1) (s₀.x 2).toNat))) :=
  encodeWith_correct false s₀ hp

end VB64.Arm
