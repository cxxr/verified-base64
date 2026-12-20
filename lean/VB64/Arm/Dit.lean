import VB64.Arm.Safety
import VB64.Arm.EncodeMain
import VB64.Arm.DecodeRaw
import VB64.Access

/-!
# AArch64: running under PSTATE.DIT

`withDit p` reads DIT into x4, turns DIT on if it was off, runs `p`, and turns
it back off only if it was off at entry. A caller that already runs with DIT
on pays for one `mrs` and two not-taken branches; otherwise the two DIT writes
are the cost.

* `withDit_exec`: `p` runs from the entry state with DIT on (`ditEntry`), DIT
  is restored on return, and the trace is `p`'s trace between two branches on
  the caller's DIT setting.
* `withDit_checked`: in every run, each instruction other than the wrapper's own
  DIT reads and writes starts with DIT on (`underDit`). `p` never writes DIT or
  x4 (`keepsDit`).
* `*Dit_correct`, `*Dit_ct`, `*Dit_abi`, `*Dit_dit` for all four routines.
-/

set_option linter.unusedSectionVars false

namespace VB64.Arm
open Instr

def ditBits (b : Bool) : BitVec 64 := if b then BitVec.ofNat 64 (2 ^ 24) else 0

/-- The state `p` starts in: x4 holds the caller's DIT bit, DIT is on. -/
def ditEntry (s : State) : State := { s.setX 4 (ditBits s.dit) with dit := true }

/-- Instructions that write neither DIT nor x4. -/
def keepsDit (i : Instr) : Bool :=
  writesX i != some 4 && match i with | .ditSet _ => false | _ => true

theorem setVs_dit (s : State) (t : Reg) (vs : List V) : (s.setVs t vs).dit = s.dit := by
  induction vs generalizing s t with
  | nil => rfl
  | cons v vs ih => simp only [State.setVs, ih]; rfl

theorem keepsDit_sound : ∀ i, keepsDit i = true → ∀ s,
    (fun s : State => (s.x 4, s.dit)) (step i s) = (fun s : State => (s.x 4, s.dit)) s := by
  intro i hi s
  simp only [keepsDit, Bool.and_eq_true, bne_iff_ne, ne_eq] at hi
  simp only [Prod.mk.injEq]
  refine ⟨step_x_frame i s 4 hi.1, ?_⟩
  cases i <;> simp only [step, ldN, stN, State.setX, State.setV, setVs_dit] <;> simp_all

theorem test_dit {s : State} {d : Bool} (h : s.x 4 = ditBits d) : isa.test (.eqi 4 0) s = !d := by
  cases d <;> simp [test, h, ditBits]

theorem with_dit_self (s : State) {b : Bool} (h : s.dit = b) : { s with dit := b } = s := by
  cases s; simp_all

namespace Isa
variable {M : VB64.Isa}

theorem exec_block_inv {is : List M.Instr} {s s' t} (e : M.Exec (.block is) s s' t) :
    s' = M.runBlock is s ∧ t = M.blockLeak is s := by
  cases e; exact ⟨rfl, rfl⟩

theorem exec_seq_inv {p q : Prog M.Instr M.Cond} {s s' t} (e : M.Exec (.seq p q) s s' t) :
    ∃ s₁ t₁ t₂, M.Exec p s s₁ t₁ ∧ M.Exec q s₁ s' t₂ ∧ t = t₁ ++ t₂ := by
  cases e with | seq e₁ e₂ => exact ⟨_, _, _, e₁, e₂, rfl⟩

theorem exec_ite_inv {c} {p q : Prog M.Instr M.Cond} {s s' t} (e : M.Exec (.ite c p q) s s' t) :
    (M.test c s = true ∧ ∃ t', M.Exec p s s' t' ∧ t = .branch true :: t') ∨
    (M.test c s = false ∧ ∃ t', M.Exec q s s' t' ∧ t = .branch false :: t') := by
  cases e with
  | iteT h e => exact Or.inl ⟨h, _, e, rfl⟩
  | iteF h e => exact Or.inr ⟨h, _, e, rfl⟩

end Isa

theorem withDit_exec (p : P) (hp : isa.progAll keepsDit p = true) {s s' : State} {t : List Obs}
    (e : isa.Exec (withDit p) s s' t) :
    s'.dit = s.dit ∧ ∃ s₂ t₁, isa.Exec p (ditEntry s) s₂ t₁ ∧
      t = .branch (!s.dit) :: (t₁ ++ [.branch (!s.dit)]) := by
  obtain ⟨s₁, t₀, tr, e1, e2, rfl⟩ := Isa.exec_seq_inv e
  obtain ⟨rfl, rfl⟩ := Isa.exec_block_inv e1
  obtain ⟨s₂, tOn, tr', eOn, e3, rfl⟩ := Isa.exec_seq_inv e2
  obtain ⟨s₃, tB, tOff, eB, eOff, rfl⟩ := Isa.exec_seq_inv e3
  have hx : (isa.runBlock [mrsDit 4] s).x 4 = ditBits s.dit := by
    simp [Isa.runBlock, step, State.setX, ditBits]
  have hl0 : isa.blockLeak [mrsDit 4] s = [] := rfl
  have hent : s₂ = ditEntry s ∧ tOn = [.branch (!s.dit)] := by
    rcases Isa.exec_ite_inv eOn with ⟨ht, t', eb, rfl⟩ | ⟨ht, t', eb, rfl⟩
    · obtain ⟨rfl, rfl⟩ := Isa.exec_block_inv eb
      rw [test_dit hx] at ht; simp only [Bool.not_eq_true'] at ht
      refine ⟨rfl, ?_⟩; rw [ht]; rfl
    · obtain ⟨rfl, rfl⟩ := Isa.exec_block_inv eb
      rw [test_dit hx] at ht; simp only [Bool.not_eq_false'] at ht
      refine ⟨?_, by rw [ht]; rfl⟩
      show isa.runBlock [mrsDit 4] s = { isa.runBlock [mrsDit 4] s with dit := true }
      exact (with_dit_self (isa.runBlock [mrsDit 4] s) ht).symm
  obtain ⟨rfl, rfl⟩ := hent
  have pres := isa.exec_preserves (fun s : State => (s.x 4, s.dit)) keepsDit keepsDit_sound hp eB
  simp only [Prod.mk.injEq] at pres
  have h4 : s₃.x 4 = ditBits s.dit := pres.1
  refine ⟨?_, _, _, eB, ?_⟩ <;> rcases Isa.exec_ite_inv eOff with ⟨ht, t', eb, rfl⟩ | ⟨ht, t', eb, rfl⟩ <;>
    obtain ⟨rfl, rfl⟩ := Isa.exec_block_inv eb <;> rw [test_dit h4] at ht
  · simp only [Bool.not_eq_true'] at ht; exact ht.symm
  · simp only [Bool.not_eq_false'] at ht; rw [ht]; exact pres.2
  · simp [Isa.blockLeak, isa, leak, ht]
  · simp [Isa.blockLeak, isa, leak, ht]

/-- Only instructions that read or write DIT itself may start with DIT off. -/
def underDit (i : Instr) (s : State) : Prop :=
  s.dit = true ∨ match i with | .mrsDit _ | .ditSet _ => True | _ => False

theorem keepsDit_checked (p : P) (hp : isa.progAll keepsDit p = true) :
    isa.Triple underDit (fun s : State => s.dit = true) p (fun s : State => s.dit = true) := by
  open VB64.Isa in
  induction p with
  | block is =>
    apply Triple.block
    intro s h
    induction is generalizing s with
    | nil => exact ⟨trivial, h⟩
    | cons i is ih =>
      simp only [progAll, List.all_cons, Bool.and_eq_true] at hp
      have hd : (step i s).dit = true := by
        have := keepsDit_sound i hp.1 s
        simp only [Prod.mk.injEq] at this; rw [this.2]; exact h
      obtain ⟨a, b⟩ := ih (by simpa [progAll] using hp.2) (step i s) hd
      exact ⟨⟨Or.inl h, a⟩, b⟩
  | seq p q ihp ihq => simp only [progAll, Bool.and_eq_true] at hp; exact Triple.seq (ihp hp.1) (ihq hp.2)
  | ite c p q ihp ihq =>
    simp only [progAll, Bool.and_eq_true] at hp
    exact Triple.branch (Triple.pre (ihp hp.1) fun _ h => h.1) (Triple.pre (ihq hp.2) fun _ h => h.1)
  | «while» c p ih => exact Triple.loop (Triple.pre (ih (by simpa [progAll] using hp)) fun _ h => h.1)

theorem withDit_checked (p : P) (hp : isa.progAll keepsDit p = true) {s s' : State} {t : List Obs}
    (e : isa.Exec (withDit p) s s' t) : isa.Checked underDit (withDit p) s s' t ∧ s'.dit = s.dit := by
  open VB64.Isa in
  have T : isa.Triple underDit (fun _ => True) (withDit p) (fun _ => True) := by
    refine Triple.seq (Q := fun s : State => s.x 4 = ditBits s.dit) (Triple.block fun s _ => ⟨⟨Or.inr trivial, trivial⟩, by
      simp [Isa.runBlock, step, State.setX, ditBits]⟩) ?_
    refine Triple.seq (Q := fun s : State => s.dit = true) (Triple.branch ?_ ?_) ?_
    · exact Triple.block fun s _ => ⟨⟨Or.inr trivial, trivial⟩, rfl⟩
    · refine Triple.block fun s h => ⟨trivial, ?_⟩
      have := test_dit h.1; rw [h.2] at this
      show s.dit = true
      simpa using this.symm
    refine Triple.seq (keepsDit_checked p hp) (Triple.branch ?_ ?_)
    · exact Triple.block fun s _ => ⟨⟨Or.inr trivial, trivial⟩, trivial⟩
    · exact Triple.block fun s _ => ⟨trivial, trivial⟩
  exact ⟨(T e trivial).1, (withDit_exec p hp e).1⟩

theorem withDit_correct (p : P) (s₀ : State) (Q : State → Prop) (hQ : ∀ s b, Q s → Q { s with dit := b })
    (hp : isa.Terminates p (ditEntry s₀) Q) : isa.Terminates (withDit p) s₀ Q := by
  apply Isa.seq_rule (· = isa.runBlock [mrsDit 4] s₀) (Isa.block_rule rfl)
  rintro _ rfl
  have hx : (isa.runBlock [mrsDit 4] s₀).x 4 = ditBits s₀.dit := by
    simp [Isa.runBlock, step, State.setX, ditBits]
  apply Isa.seq_rule (· = ditEntry s₀)
  · apply Isa.ite_rule <;> intro ht <;> apply Isa.block_rule <;> rw [test_dit hx] at ht
    · rfl
    · simp only [Bool.not_eq_false'] at ht
      exact (with_dit_self (isa.runBlock [mrsDit 4] s₀) ht).symm
  rintro _ rfl
  apply Isa.seq_rule Q hp
  intro s hs
  apply Isa.ite_rule <;> intro _ <;> apply Isa.block_rule
  · exact hQ s false hs
  · exact hs

theorem withDit_ct (p : P) (hp : isa.progAll keepsDit p = true)
    (hct : ∀ {s₁ s₂ s₁' s₂' t₁ t₂}, isa.Exec p s₁ s₁' t₁ → isa.Exec p s₂ s₂' t₂ →
      (∀ r : Reg, r.val < 3 → s₁.x r = s₂.x r) → t₁ = t₂)
    {s₁ s₂ s₁' s₂' t₁ t₂} (e₁ : isa.Exec (withDit p) s₁ s₁' t₁) (e₂ : isa.Exec (withDit p) s₂ s₂' t₂)
    (h : ∀ r : Reg, r.val < 3 → s₁.x r = s₂.x r) (hd : s₁.dit = s₂.dit) : t₁ = t₂ := by
  obtain ⟨-, a₁, b₁, ea, rfl⟩ := withDit_exec p hp e₁
  obtain ⟨-, a₂, b₂, eb, rfl⟩ := withDit_exec p hp e₂
  rw [hct ea eb (fun r hr => ?_), hd]
  have h4 : r ≠ 4 := by rintro rfl; exact absurd hr (by decide)
  simp [ditEntry, State.setX, h4, h r hr]

section
set_option maxRecDepth 100000
variable [Alphabet]

theorem encode_keepsDit : isa.progAll keepsDit encode = true := by decide_alphabet
theorem encodeRaw_keepsDit : isa.progAll keepsDit encodeRaw = true := by decide_alphabet
theorem decode_keepsDit : isa.progAll keepsDit decode = true := by decide_alphabet
theorem decodeRaw_keepsDit : isa.progAll keepsDit decodeRaw = true := by decide_alphabet

/-- `encodeDit` computes what `encode` does. -/
theorem encodeDit_correct (s₀ : State) (hp : EncPre true s₀) :
    isa.Terminates encodeDit s₀ (fun s' =>
      s'.x 0 = BitVec.ofNat 64 (encCap true (s₀.x 2).toNat) ∧
      s'.mem = s₀.mem.write (s₀.x 0) (VB64.encode (s₀.mem.read (s₀.x 1) (s₀.x 2).toNat))) :=
  withDit_correct encode s₀ _ (fun _ _ h => h) (encode_correct (ditEntry s₀) ⟨hp.src, hp.dst, hp.disj⟩)

/-- Every instruction of `encode` runs with DIT on, and the caller's DIT is restored. -/
theorem encodeDit_dit {s s' t} (e : isa.Exec encodeDit s s' t) :
    isa.Checked underDit encodeDit s s' t ∧ s'.dit = s.dit := withDit_checked encode encode_keepsDit e

/-- The trace depends only on x0..x2 and on whether the caller had DIT on. -/
theorem encodeDit_ct {s₁ s₂ s₁' s₂' t₁ t₂}
    (e₁ : isa.Exec encodeDit s₁ s₁' t₁) (e₂ : isa.Exec encodeDit s₂ s₂' t₂)
    (h : ∀ r : Reg, r.val < 3 → s₁.x r = s₂.x r) (hd : s₁.dit = s₂.dit) : t₁ = t₂ :=
  withDit_ct encode encode_keepsDit (fun e₁ e₂ h => encode_ct e₁ e₂ h) e₁ e₂ h hd

theorem encodeDit_abi {s s' t} (e : isa.Exec encodeDit s s' t) : preserved s' = preserved s :=
  isa.exec_preserves preserved abiOK abiOK_sound (by decide_alphabet) e

/-- `encodeRawDit` computes what `encodeRaw` does. -/
theorem encodeRawDit_correct (s₀ : State) (hp : EncPre false s₀) :
    isa.Terminates encodeRawDit s₀ (fun s' =>
      s'.x 0 = BitVec.ofNat 64 (encCap false (s₀.x 2).toNat) ∧
      s'.mem = s₀.mem.write (s₀.x 0) (VB64.encodeRaw (s₀.mem.read (s₀.x 1) (s₀.x 2).toNat))) :=
  withDit_correct encodeRaw s₀ _ (fun _ _ h => h) (encodeRaw_correct (ditEntry s₀) ⟨hp.src, hp.dst, hp.disj⟩)

/-- Every instruction of `encodeRaw` runs with DIT on, and the caller's DIT is restored. -/
theorem encodeRawDit_dit {s s' t} (e : isa.Exec encodeRawDit s s' t) :
    isa.Checked underDit encodeRawDit s s' t ∧ s'.dit = s.dit := withDit_checked encodeRaw encodeRaw_keepsDit e

/-- The trace depends only on x0..x2 and on whether the caller had DIT on. -/
theorem encodeRawDit_ct {s₁ s₂ s₁' s₂' t₁ t₂}
    (e₁ : isa.Exec encodeRawDit s₁ s₁' t₁) (e₂ : isa.Exec encodeRawDit s₂ s₂' t₂)
    (h : ∀ r : Reg, r.val < 3 → s₁.x r = s₂.x r) (hd : s₁.dit = s₂.dit) : t₁ = t₂ :=
  withDit_ct encodeRaw encodeRaw_keepsDit (fun e₁ e₂ h => encodeRaw_ct e₁ e₂ h) e₁ e₂ h hd

theorem encodeRawDit_abi {s s' t} (e : isa.Exec encodeRawDit s s' t) : preserved s' = preserved s :=
  isa.exec_preserves preserved abiOK abiOK_sound (by decide_alphabet) e

/-- `decodeDit` computes what `decode` does. -/
theorem decodeDit_correct (s₀ : State) (hp : DecPre true s₀) :
    isa.Terminates decodeDit s₀ (fun s' =>
      ∃ W : List Byte, W.length ≤ decCap true (s₀.x 2).toNat ∧ s'.mem = s₀.mem.write (s₀.x 0) W ∧
        match VB64.decode (s₀.mem.read (s₀.x 1) (s₀.x 2).toNat) with
        | some out => out <+: W ∧ s'.x 0 = BitVec.ofNat 64 out.length
        | none => s'.x 0 = BitVec.allOnes 64) :=
  withDit_correct decode s₀ _ (fun _ _ h => h) (decode_correct (ditEntry s₀) ⟨hp.src, hp.dst, hp.disj⟩)

/-- Every instruction of `decode` runs with DIT on, and the caller's DIT is restored. -/
theorem decodeDit_dit {s s' t} (e : isa.Exec decodeDit s s' t) :
    isa.Checked underDit decodeDit s s' t ∧ s'.dit = s.dit := withDit_checked decode decode_keepsDit e

/-- The trace depends only on x0..x2 and on whether the caller had DIT on. -/
theorem decodeDit_ct {s₁ s₂ s₁' s₂' t₁ t₂}
    (e₁ : isa.Exec decodeDit s₁ s₁' t₁) (e₂ : isa.Exec decodeDit s₂ s₂' t₂)
    (h : ∀ r : Reg, r.val < 3 → s₁.x r = s₂.x r) (hd : s₁.dit = s₂.dit) : t₁ = t₂ :=
  withDit_ct decode decode_keepsDit (fun e₁ e₂ h => decode_ct e₁ e₂ h) e₁ e₂ h hd

theorem decodeDit_abi {s s' t} (e : isa.Exec decodeDit s s' t) : preserved s' = preserved s :=
  isa.exec_preserves preserved abiOK abiOK_sound (by decide_alphabet) e

/-- `decodeRawDit` computes what `decodeRaw` does. -/
theorem decodeRawDit_correct (s₀ : State) (hp : DecPre false s₀) :
    isa.Terminates decodeRawDit s₀ (fun s' =>
      ∃ W : List Byte, W.length ≤ decCap false (s₀.x 2).toNat ∧ s'.mem = s₀.mem.write (s₀.x 0) W ∧
        match VB64.decodeRaw (s₀.mem.read (s₀.x 1) (s₀.x 2).toNat) with
        | some out => out <+: W ∧ s'.x 0 = BitVec.ofNat 64 out.length
        | none => s'.x 0 = BitVec.allOnes 64) :=
  withDit_correct decodeRaw s₀ _ (fun _ _ h => h) (decodeRaw_correct (ditEntry s₀) ⟨hp.src, hp.dst, hp.disj⟩)

/-- Every instruction of `decodeRaw` runs with DIT on, and the caller's DIT is restored. -/
theorem decodeRawDit_dit {s s' t} (e : isa.Exec decodeRawDit s s' t) :
    isa.Checked underDit decodeRawDit s s' t ∧ s'.dit = s.dit := withDit_checked decodeRaw decodeRaw_keepsDit e

/-- The trace depends only on x0..x2 and on whether the caller had DIT on. -/
theorem decodeRawDit_ct {s₁ s₂ s₁' s₂' t₁ t₂}
    (e₁ : isa.Exec decodeRawDit s₁ s₁' t₁) (e₂ : isa.Exec decodeRawDit s₂ s₂' t₂)
    (h : ∀ r : Reg, r.val < 3 → s₁.x r = s₂.x r) (hd : s₁.dit = s₂.dit) : t₁ = t₂ :=
  withDit_ct decodeRaw decodeRaw_keepsDit (fun e₁ e₂ h => decodeRaw_ct e₁ e₂ h) e₁ e₂ h hd

theorem decodeRawDit_abi {s s' t} (e : isa.Exec decodeRawDit s s' t) : preserved s' = preserved s :=
  isa.exec_preserves preserved abiOK abiOK_sound (by decide_alphabet) e

end

end VB64.Arm
