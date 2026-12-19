import VB64.X86.EncodeProof

/-! # x86-64 encode: the whole functions -/

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace VB64.X86
open Instr

variable [A : Alphabet]

/-- Caller obligations (System V: rdi dst, rsi src, rdx n): buffers do not
    wrap around the address space and the output does not overlap the input. -/
structure EncPre (pad : Bool) (s : State) : Prop where
  src : (s.r rsi).toNat + (s.r rdx).toNat < 2 ^ 64
  dst : (s.r rdi).toNat + encCap pad (s.r rdx).toNat < 2 ^ 64
  disj : (s.r rdi).toNat + encCap pad (s.r rdx).toNat ≤ (s.r rsi).toNat ∨
         (s.r rsi).toNat + (s.r rdx).toNat ≤ (s.r rdi).toNat

abbrev einp (s₀ : State) : List Byte := s₀.mem.read (s₀.r rsi) (s₀.r rdx).toNat

structure EncInv (s₀ : State) (j : Nat) (s : State) : Prop where
  mod3 : j % 3 = 0
  le : j ≤ (s₀.r rdx).toNat
  di : s.r rdi = s₀.r rdi + BitVec.ofNat 64 (j / 3 * 4)
  si : s.r rsi = s₀.r rsi + BitVec.ofNat 64 j
  dx : s.r rdx = BitVec.ofNat 64 ((s₀.r rdx).toNat - j)
  d8 : s.r r8 = s₀.r rdi
  mem : s.mem = s₀.mem.write (s₀.r rdi) (VB64.encode ((einp s₀).take j))

theorem enc_len_take {s₀ s : State} {j : Nat} (hI : EncInv s₀ j s) :
    (VB64.encode ((einp s₀).take j)).length = j / 3 * 4 := by
  rw [encode_length]; simp; have := hI.mod3; have := hI.le; omega

theorem enc_read {pad : Bool} {s₀ s : State} {j c : Nat} (hp : EncPre pad s₀) (hI : EncInv s₀ j s)
    (hc : j + c ≤ (s₀.r rdx).toNat) :
    s.mem.read (s.r rsi) c = ((einp s₀).drop j).take c := by
  have hlen := enc_len_take hI
  rw [hI.mem, hI.si, Mem.read_write_disjoint, Mem.read_sub _ _ _ _ _ hc]
  · rw [toNat_add_of_lt (by have := hp.src; omega)]; have := hp.src; omega
  · have := hp.dst; have := encCap_ge pad (s₀.r rdx).toNat; rw [hlen]; omega
  · rw [toNat_add_of_lt (by have := hp.src; omega), hlen]
    have := hp.disj; have := encCap_ge pad (s₀.r rdx).toNat; omega

theorem enc_advance {pad : Bool} {s₀ s s' : State} {j c : Nat} (hp : EncPre pad s₀) (hI : EncInv s₀ j s)
    (hc3 : c % 3 = 0) (hc : j + c ≤ (s₀.r rdx).toNat) (hS : EncStep c s s') :
    EncInv s₀ (j + c) s' := by
  have hn := (s₀.r rdx).isLt
  have hlen := enc_len_take hI
  refine ⟨by have := hI.mod3; omega, hc, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hS.rdi, hI.di, BitVec.add_assoc, ofNat_add_ofNat]; congr 2; have := hI.mod3; omega
  · rw [hS.rsi, hI.si, BitVec.add_assoc, ofNat_add_ofNat]
  · rw [hS.rdx, hI.dx, ofNat_sub_ofNat _ _ (by omega) (by omega)]; congr 1; omega
  · rw [hS.r8, hI.d8]
  · rw [hS.mem, enc_read hp hI hc, hI.di]
    conv => lhs; rw [hI.mem]
    rw [← hlen, Mem.write_append, ← encode_append _ _ (by simp; have := hI.mod3; have := hI.le; omega),
      ← List.take_add]
    have := hp.dst; have := encCap_ge pad (s₀.r rdx).toNat; rw [encode_length, encode_length]; simp
    have := hI.mod3; have := hI.le; omega

/-- What the scalar part leaves behind. -/
def EncDone (pad : Bool) (s₀ s : State) : Prop :=
  s.mem = s₀.mem.write (s₀.r rdi) (enc pad (einp s₀)) ∧
  s.r rdi = s₀.r rdi + BitVec.ofNat 64 (encCap pad (s₀.r rdx).toNat) ∧ s.r r8 = s₀.r rdi

theorem enc_tail {pad : Bool} {s₀ s s' : State} {j r : Nat} (hp : EncPre pad s₀) (hI : EncInv s₀ j s)
    (hr : j + r = (s₀.r rdx).toNat) (hS : TailStep pad r s s') : EncDone pad s₀ s' := by
  have hlen := enc_len_take hI
  have hcap := encCap_add pad j r hI.mod3
  rw [hr] at hcap
  refine ⟨?_, ?_, ?_⟩
  · rw [hS.mem, enc_read hp hI (by omega), hI.di]
    conv => lhs; rw [hI.mem]
    rw [← hlen, Mem.write_append, ← enc_append _ _ _ (by simp; have := hI.mod3; have := hI.le; omega),
      ← List.take_add, show j + r = (s₀.r rdx).toNat from hr, List.take_of_length_le (by simp)]
    · have := hp.dst
      rw [hlen, enc_length]; simp only [List.length_take, List.length_drop, Mem.read_length]
      rw [show min r ((s₀.r rdx).toNat - j) = r by omega]; omega
  · rw [hS.rdi, hI.di, BitVec.add_assoc, ofNat_add_ofNat, hcap]
  · rw [hS.r8, hI.d8]

theorem enc_scalar_part (pad : Bool) (s₀ : State) (hp : EncPre pad s₀) (s : State) (hI : ∃ j, EncInv s₀ j s) :
    isa.Terminates (encScalarPart pad) s (EncDone pad s₀) := by
  have hn := (s₀.r rdx).isLt
  obtain ⟨j, hI⟩ := hI
  apply Isa.seq_rule (fun s => ∃ j, EncInv s₀ j s ∧ (s₀.r rdx).toNat - j < 3)
  · refine (Isa.while_rule (M := isa) (fun k t => EncInv s₀ (j + 3 * k) t) ((s₀.r rdx).toNat + 1) ?_ ?_ 0 s
      (by simpa using hI)).mono ?_
    · intro k s hI ht
      rw [test_geu (by omega) (by omega) hI.dx] at ht; simp at ht; have := hI.le; omega
    · intro k s hI ht
      rw [test_geu (by omega) (by omega) hI.dx] at ht; simp at ht
      apply Isa.block_rule
      have := enc_advance hp hI (by omega) (by have := hI.le; omega) (scalar_step s)
      rwa [show j + 3 * (k + 1) = j + 3 * k + 3 by omega]
    · intro s ⟨k, hk, ht⟩
      refine ⟨_, hk, ?_⟩
      rw [test_geu (by omega) (by have := hk.le; omega) hk.dx] at ht; simp at ht; exact ht
  · intro s ⟨j, hI, hlt⟩
    have hle := hI.le
    apply Isa.ite_rule
    · intro ht
      rw [test_eqi (by omega) (by omega) hI.dx] at ht; simp at ht
      exact Isa.block_rule (enc_tail hp hI (by omega) (tail_step pad 1 (by simp) s))
    · intro hf
      rw [test_eqi (by omega) (by omega) hI.dx] at hf; simp at hf
      apply Isa.ite_rule
      · intro ht
        rw [test_eqi (by omega) (by omega) hI.dx] at ht; simp at ht
        exact Isa.block_rule (enc_tail hp hI (by omega) (tail_step pad 2 (by simp) s))
      · intro hf2
        rw [test_eqi (by omega) (by omega) hI.dx] at hf2; simp at hf2
        apply Isa.block_rule
        have hj : j = (s₀.r rdx).toNat := by omega
        refine ⟨?_, ?_, hI.d8⟩
        · show s.mem = _
          rw [hI.mem, hj, List.take_of_length_le (by simp), enc_full _ _ (by simp; have := hI.mod3; omega)]
        · show s.r rdi = _
          have := encCap_add pad j 0 hI.mod3
          rw [Nat.add_zero, show encCap pad 0 = 0 by cases pad <;> rfl, Nat.add_zero] at this
          rw [hI.di, ← hj, this]

theorem enc_final (pad : Bool) (s₀ s : State) (h : EncDone pad s₀ s) :
    (isa.runBlock encodeFinal s).r rax = BitVec.ofNat 64 (encCap pad (s₀.r rdx).toNat) ∧
    (isa.runBlock encodeFinal s).mem = s₀.mem.write (s₀.r rdi) (enc pad (einp s₀)) := by
  obtain ⟨hm, h7, h8⟩ := h
  refine ⟨?_, ?_⟩
  · simp only [encodeFinal]; rsimp
    simp only [rax, rdi, r8] at h7 h8 ⊢
    simp only [if_true, h7, h8]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_add]; omega
  · rw [mem_block (by decide), hm]

theorem enc_init (s₀ : State) (s : State) (h7 : s.r rdi = s₀.r rdi) (h6 : s.r rsi = s₀.r rsi)
    (h2 : s.r rdx = s₀.r rdx) (h8 : s.r r8 = s₀.r rdi) (hm : s.mem = s₀.mem) : EncInv s₀ 0 s :=
  ⟨rfl, by omega, by simp [h7], by simp [h6], by simp [h2], h8, by simp [hm, Mem.write_nil, VB64.encode]⟩

/-- Functional correctness of the scalar encoders: they terminate, return the
    encoded length in rax, and memory afterwards is the initial memory with
    exactly the spec's encoding written at dst. -/
theorem encodeScalarWith_correct (pad : Bool) (s₀ : State) (hp : EncPre pad s₀) :
    isa.Terminates (encodeScalarWith pad) s₀ (fun s' =>
      s'.r rax = BitVec.ofNat 64 (encCap pad (s₀.r rdx).toNat) ∧
      s'.mem = s₀.mem.write (s₀.r rdi) (enc pad (s₀.mem.read (s₀.r rsi) (s₀.r rdx).toNat))) := by
  apply Isa.seq_rule (EncDone pad s₀) _ (fun s h => Isa.block_rule (enc_final pad s₀ s h))
  apply Isa.seq_rule (EncInv s₀ 0) _ (fun s h => enc_scalar_part pad s₀ hp s ⟨0, h⟩)
  apply Isa.block_rule
  apply enc_init <;> (rsimp <;> simp [rdi, rsi, rdx, r8])

/-- `vb64_encode_x64`. -/
theorem encodeScalar_correct (s₀ : State) (hp : EncPre true s₀) :
    isa.Terminates encodeScalar s₀ (fun s' =>
      s'.r rax = BitVec.ofNat 64 (encCap true (s₀.r rdx).toNat) ∧
      s'.mem = s₀.mem.write (s₀.r rdi) (VB64.encode (s₀.mem.read (s₀.r rsi) (s₀.r rdx).toNat))) :=
  encodeScalarWith_correct true s₀ hp

/-- `vb64url_encode_x64`. -/
theorem encodeRawScalar_correct (s₀ : State) (hp : EncPre false s₀) :
    isa.Terminates encodeRawScalar s₀ (fun s' =>
      s'.r rax = BitVec.ofNat 64 (encCap false (s₀.r rdx).toNat) ∧
      s'.mem = s₀.mem.write (s₀.r rdi) (VB64.encodeRaw (s₀.mem.read (s₀.r rsi) (s₀.r rdx).toNat))) :=
  encodeScalarWith_correct false s₀ hp

def encSetup : List Instr := [mov r8 rdi] ++ encConsts

theorem enc_setup_regs (s₀ : State) : EncRegs (isa.runBlock encSetup s₀) := by
  constructor <;> (simp only [encSetup, encConsts]; vsimp; simp)

/-- The SSSE3 loop followed by the scalar part, from any point of the invariant. -/
theorem enc_sse_part (pad : Bool) (s₀ : State) (hp : EncPre pad s₀) (s₁ : State) (h : ∃ j, EncInv s₀ j s₁ ∧ EncRegs s₁) :
    isa.Terminates (.seq (.while (.geu rdx 28) (.block encSseBody)) (encScalarPart pad)) s₁ (EncDone pad s₀) := by
  have hn := (s₀.r rdx).isLt
  obtain ⟨j, h₁, hR₁⟩ := h
  apply Isa.seq_rule (fun s => ∃ j, EncInv s₀ j s) _ (fun s h => enc_scalar_part pad s₀ hp s h)
  refine (Isa.while_rule (M := isa) (fun k t => EncInv s₀ (j + 24 * k) t ∧ EncRegs t) ((s₀.r rdx).toNat + 1) ?_ ?_ 0 s₁
    (by simpa using And.intro h₁ hR₁)).mono ?_
  · rintro k s ⟨hI, -⟩ ht
    rw [test_geu (by omega) (by omega) hI.dx] at ht; simp at ht; have := hI.le; omega
  · rintro k s ⟨hI, hR⟩ ht
    rw [test_geu (by omega) (by omega) hI.dx] at ht; simp at ht
    apply Isa.block_rule
    have hle := hI.le; have hm3 := hI.mod3; have hm3' := h₁.mod3
    have hsrc := hp.src; have hdst := hp.dst; have hdj := hp.disj
    have hcap := encCap_ge pad (s₀.r rdx).toNat
    have hsi : (s.r rsi).toNat = (s₀.r rsi).toNat + (j + 24 * k) := by
      rw [hI.si, toNat_add_of_lt (by omega)]
    have hdi : (s.r rdi).toNat = (s₀.r rdi).toNat + (j + 24 * k) / 3 * 4 := by
      rw [hI.di, toNat_add_of_lt (by omega)]
    have hS := sse_step s hR (by omega) (by omega) (by omega)
    have := enc_advance hp hI (by omega) (by omega) hS
    refine ⟨by rwa [show j + 24 * (k + 1) = j + 24 * k + 24 by omega], encRegs_of hS.xk hR⟩
  · rintro s ⟨k, ⟨hk, -⟩, _⟩; exact ⟨_, hk⟩

/-- Functional correctness of the SSSE3 encoders. -/
theorem encodeSsse3With_correct (pad : Bool) (s₀ : State) (hp : EncPre pad s₀) :
    isa.Terminates (encodeSsse3With pad) s₀ (fun s' =>
      s'.r rax = BitVec.ofNat 64 (encCap pad (s₀.r rdx).toNat) ∧
      s'.mem = s₀.mem.write (s₀.r rdi) (enc pad (s₀.mem.read (s₀.r rsi) (s₀.r rdx).toNat))) := by
  apply Isa.seq_rule (EncDone pad s₀) _ (fun s h => Isa.block_rule (enc_final pad s₀ s h))
  apply Isa.seq_rule (fun s => EncInv s₀ 0 s ∧ EncRegs s)
  · apply Isa.block_rule
    refine ⟨?_, enc_setup_regs s₀⟩
    apply enc_init <;> (simp only [encConsts]; vsimp <;> simp [rdi, rsi, rdx, r8])
  · rintro s₁ h₁
    exact enc_sse_part pad s₀ hp s₁ ⟨0, h₁⟩

/-- `vb64_encode_ssse3`. -/
theorem encodeSsse3_correct (s₀ : State) (hp : EncPre true s₀) :
    isa.Terminates encodeSsse3 s₀ (fun s' =>
      s'.r rax = BitVec.ofNat 64 (encCap true (s₀.r rdx).toNat) ∧
      s'.mem = s₀.mem.write (s₀.r rdi) (VB64.encode (s₀.mem.read (s₀.r rsi) (s₀.r rdx).toNat))) :=
  encodeSsse3With_correct true s₀ hp

/-- `vb64url_encode_ssse3`. -/
theorem encodeRawSsse3_correct (s₀ : State) (hp : EncPre false s₀) :
    isa.Terminates encodeRawSsse3 s₀ (fun s' =>
      s'.r rax = BitVec.ofNat 64 (encCap false (s₀.r rdx).toNat) ∧
      s'.mem = s₀.mem.write (s₀.r rdi) (VB64.encodeRaw (s₀.mem.read (s₀.r rsi) (s₀.r rdx).toNat))) :=
  encodeSsse3With_correct false s₀ hp

end VB64.X86
