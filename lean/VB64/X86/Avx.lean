import VB64.X86.EncodeMain

/-! # x86-64 AVX2: 256-bit operations as two runs of the SSE operation -/

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace VB64.X86
open Instr

variable [A : Alphabet]

def vupd (f : X → V) (d : X) (v : V) : X → V := fun i => if i = d then v else f i

/-- A straight-line run of register-to-register vector operations on one
    128-bit half of the register file. -/
def vrun : List (VOp × X × X) → (X → V) → (X → V)
  | [], f => f
  | (o, d, s) :: L, f => vrun L (vupd f d (vopF o (f d) (f s)))

def ofV256 (L : List (VOp × X × X)) : List Instr := L.map fun p => v256 p.1 p.2.1 p.2.2
def ofSse (L : List (VOp × X × X)) : List Instr := L.map fun p => p.1.sse p.2.1 p.2.2

theorem step_sse_x (o : VOp) (d s' : X) (s : State) :
    step (o.sse d s') s = { s with x := vupd s.x d (vopF o (s.x d) (s.x s')) } := by
  cases o <;> rfl

theorem v256_run (L : List (VOp × X × X)) (s : State) :
    isa.runBlock (ofV256 L) s = { s with x := vrun L s.x, y := vrun L s.y } := by
  induction L generalizing s with
  | nil => rfl
  | cons p L ih =>
    obtain ⟨o, d, s'⟩ := p
    simp only [ofV256, List.map_cons, Isa.runBlock] at ih ⊢
    rw [ih]; rfl

theorem sse_run (L : List (VOp × X × X)) (s : State) :
    isa.runBlock (ofSse L) s = { s with x := vrun L s.x } := by
  induction L generalizing s with
  | nil => rfl
  | cons p L ih =>
    obtain ⟨o, d, s'⟩ := p
    simp only [ofSse, List.map_cons, Isa.runBlock] at ih ⊢
    rw [step_sse_x, ih]; rfl

theorem vupd_self (f : X → V) (d : X) : vupd f d (f d) = f := by
  funext i; simp only [vupd]; split <;> simp_all

/-- The vector registers `vrun L` writes. -/
def vwrites (L : List (VOp × X × X)) : List X := L.map fun p => p.2.1

theorem vrun_frame (L : List (VOp × X × X)) (f : X → V) (k : X) (hk : k ∉ vwrites L) :
    vrun L f k = f k := by
  induction L generalizing f with
  | nil => rfl
  | cons p L ih =>
    obtain ⟨o, d, s'⟩ := p
    simp only [vwrites, List.map_cons, List.mem_cons, not_or] at hk
    simp only [vrun]; rw [ih _ hk.2]; simp only [vupd, if_neg hk.1]

/-! ## The encode data path -/

def encMidL (a b c : X) : List (VOp × X × X) :=
  [(.pshufb, a, 7), (.movdqa, b, a), (.pand, b, 8), (.pmulhuw, b, 9), (.pand, a, 10), (.pmullw, a, 11),
   (.por, a, b), (.movdqa, b, a), (.psubusb, b, 12), (.movdqa, c, 13), (.pcmpgtb, c, a), (.pand, c, 14),
   (.por, b, c), (.movdqa, c, 15), (.pshufb, c, b), (.paddb, a, c)]

theorem encSsePre_eq (off : Nat) (a b c : X) :
    encSsePre off a b c = [loadu a rsi off] ++ ofSse (encMidL a b c) := rfl
theorem encAvx_eq (off : Nat) (a b c : X) :
    encAvx off a b c = [vloadx a rsi off, vinsert a rsi (off + 12)] ++ ofV256 (encMidL a b c) ++
      [vstore rdi (off / 3 * 4) a] := rfl

/-- A state whose memory at address `0..15` holds `v`, to run the SSE lemma on. -/
def probe (f : X → V) (v : V) : State :=
  { r := fun _ => 0, x := f, y := f, mem := fun a => v ⟨a.toNat % 16, Nat.mod_lt _ (by decide)⟩ }

theorem encMid (f : X → V) (a b c : X) (h : (a, b, c) = (0, 1, 2) ∨ (a, b, c) = (3, 4, 5))
    (hR : EncRegs (probe f (f a))) : vrun (encMidL a b c) f a = encCore (f a) := by
  have := encSsePre_x (probe f (f a)) hR 0 a b c h
  rw [encSsePre_eq, Isa.runBlock_append, sse_run] at this
  have hl : loadV (probe f (f a)) rsi 0 = f a := by
    funext i; simp [loadV, probe]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt i.isLt)
  simp only [Isa.runBlock, isa_step, step_loadu, hl] at this
  rw [show (probe f (f a)).setX a (f a) = probe f (f a) by
    simp only [State.setX, probe]; congr 1; exact vupd_self f a] at this
  exact this

def ySt (s : State) : State := { s with x := s.y }

theorem encRegs_probe {s : State} {f : X → V} (v : V) (hf : ∀ k : X, 7 ≤ k.val → f k = s.x k)
    (hR : EncRegs s) : EncRegs (probe f v) := encRegs_of (s' := probe f v) hf hR

theorem abc_lt' {a b c : X} (h : (a, b, c) = (0, 1, 2) ∨ (a, b, c) = (3, 4, 5)) :
    ∀ k : X, 7 ≤ k.val → k ≠ a ∧ k ∉ vwrites (encMidL a b c) := by
  rcases h with h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl, rfl⟩ := h <;> decide

theorem abc_lt {a b c : X} (h : (a, b, c) = (0, 1, 2) ∨ (a, b, c) = (3, 4, 5)) (k : X) (hk : 7 ≤ k.val) :
    k ≠ a ∧ k ∉ vwrites (encMidL a b c) := abc_lt' h k hk

theorem encAvx_run (s : State) (hR : EncRegs s) (hRy : EncRegs (ySt s)) (off : Nat) (a b c : X)
    (h : (a, b, c) = (0, 1, 2) ∨ (a, b, c) = (3, 4, 5)) :
    (isa.runBlock (encAvx off a b c) s).mem =
      s.mem.write (s.r rdi + BitVec.ofNat 64 (off / 3 * 4))
        (List.ofFn (encCore (loadV s rsi off)) ++ List.ofFn (encCore (loadV s rsi (off + 12)))) ∧
    (isa.runBlock (encAvx off a b c) s).r = s.r ∧
    (∀ k : X, 7 ≤ k.val → (isa.runBlock (encAvx off a b c) s).x k = s.x k ∧
      (isa.runBlock (encAvx off a b c) s).y k = s.y k) := by
  rw [encAvx_eq, Isa.runBlock_append, Isa.runBlock_append, v256_run]
  have e1 : isa.runBlock [vloadx a rsi off, vinsert a rsi (off + 12)] s =
      { s with x := vupd s.x a (loadV s rsi off), y := vupd s.y a (loadV s rsi (off + 12)) } := by
    simp only [Isa.runBlock, isa_step, step]
    congr 1 <;> funext i <;> simp only [vupd, loadV] <;> split <;> rfl
  rw [e1]
  have hx : ∀ k : X, 7 ≤ k.val → vupd s.x a (loadV s rsi off) k = s.x k := fun k hk => by
    simp only [vupd, if_neg (abc_lt h k hk).1]
  have hy : ∀ k : X, 7 ≤ k.val → vupd s.y a (loadV s rsi (off + 12)) k = (ySt s).x k := fun k hk => by
    simp only [vupd, ySt, if_neg (abc_lt h k hk).1]
  have mx := encMid _ a b c h (encRegs_probe _ hx hR)
  have my := encMid _ a b c h (encRegs_probe _ hy hRy)
  simp only [vupd, if_pos rfl, if_true] at mx my
  refine ⟨?_, rfl, fun k hk => ⟨?_, ?_⟩⟩
  · simp only [Isa.runBlock, isa_step, step]
    rw [mx, my]
  · simp only [Isa.runBlock, isa_step, step]
    rw [vrun_frame _ _ _ (abc_lt h k hk).2, hx k hk]
  · simp only [Isa.runBlock, isa_step, step]
    rw [vrun_frame _ _ _ (abc_lt h k hk).2, hy k hk]; rfl

theorem read24 (m : Mem) (a : BitVec 64) :
    VB64.encode (m.read a 12) ++ VB64.encode (m.read (a + BitVec.ofNat 64 12) 12) = VB64.encode (m.read a 24) := by
  rw [← encode_append _ _ (by simp), Mem.read_take _ _ 24 12 (by omega), Mem.read_sub _ _ 24 12 12 (by omega),
    ← List.take_add, List.take_of_length_le (by simp)]

theorem encAvx_mem (s : State) (hR : EncRegs s) (hRy : EncRegs (ySt s)) (off : Nat) (a b c : X)
    (h : (a, b, c) = (0, 1, 2) ∨ (a, b, c) = (3, 4, 5)) :
    (isa.runBlock (encAvx off a b c) s).mem =
      s.mem.write (s.r rdi + BitVec.ofNat 64 (off / 3 * 4)) (VB64.encode (s.mem.read (s.r rsi + BitVec.ofNat 64 off) 24)) := by
  rw [(encAvx_run s hR hRy off a b c h).1, encCore_encode, encCore_encode, ← read24, BitVec.add_assoc,
    ofNat_add_ofNat]

/-- Constants in both halves, as the AVX2 loop needs them. -/
structure AvxRegs (s : State) : Prop where
  lo : EncRegs s
  hi : EncRegs (ySt s)

theorem avxRegs_of {s s' : State} (h : ∀ k : X, 7 ≤ k.val → s'.x k = s.x k ∧ s'.y k = s.y k)
    (hA : AvxRegs s) : AvxRegs s' :=
  ⟨encRegs_of (fun k hk => (h k hk).1) hA.lo, encRegs_of (s := ySt s) (s' := ySt s') (fun k hk => (h k hk).2) hA.hi⟩

theorem avx_step (s : State) (hA : AvxRegs s)
    (hsrc : (s.r rsi).toNat + 48 < 2 ^ 64) (hdst : (s.r rdi).toNat + 64 < 2 ^ 64)
    (hd : (s.r rdi).toNat + 32 ≤ (s.r rsi).toNat + 24 ∨ (s.r rsi).toNat + 48 ≤ (s.r rdi).toNat) :
    EncStep 48 s (isa.runBlock encAvxBody s) ∧ AvxRegs (isa.runBlock encAvxBody s) := by
  rw [encAvxBody, Isa.runBlock_append, Isa.runBlock_append]
  have m0 := encAvx_mem s hA.lo hA.hi 0 0 1 2 (Or.inl rfl)
  obtain ⟨-, r0, k0⟩ := encAvx_run s hA.lo hA.hi 0 0 1 2 (Or.inl rfl)
  generalize isa.runBlock (encAvx 0 0 1 2) s = s1 at m0 r0 k0
  have hA1 := avxRegs_of k0 hA
  have m1 := encAvx_mem s1 hA1.lo hA1.hi 24 3 4 5 (Or.inr rfl)
  obtain ⟨-, r1, k1⟩ := encAvx_run s1 hA1.lo hA1.hi 24 3 4 5 (Or.inr rfl)
  generalize isa.runBlock (encAvx 24 3 4 5) s1 = s2 at m1 r1 k1
  have hl0 : (VB64.encode (s.mem.read (s.r rsi + BitVec.ofNat 64 0) 24)).length = 32 := by
    rw [encode_length]; simp
  have rd : s1.mem.read (s.r rsi + BitVec.ofNat 64 24) 24 = s.mem.read (s.r rsi + BitVec.ofNat 64 24) 24 := by
    rw [m0, Mem.read_write_disjoint]
    · rw [toNat_add_of_lt (by omega)]; omega
    · rw [add_ofNat_zero, hl0]; omega
    · rw [add_ofNat_zero, hl0, toNat_add_of_lt (by omega)]; omega
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [mem_block (is := [addi rsi 48, addi rdi 64, subi rdx 48]) (by decide), m1, r0, rd, m0]
    rw [show (0 / 3 * 4 : Nat) = 0 from rfl, show (24 / 3 * 4 : Nat) = 32 from rfl, add_ofNat_zero,
      add_ofNat_zero, show (32 : Nat) = (VB64.encode (s.mem.read (s.r rsi) 24)).length by
        rw [encode_length]; simp, Mem.write_append _ _ _ _ (by simp [encode_length]),
      ← encode_append _ _ (by simp), Mem.read_take _ _ 48 24 (by omega), Mem.read_sub _ _ 48 24 24 (by omega),
      ← List.take_add, List.take_of_length_le (by simp)]
  · rsimp; simp [rdi, rsi, rdx, r1, r0]
  · rsimp; simp [rdi, rsi, rdx, r1, r0]
  · rsimp; simp [rdi, rsi, rdx, r1, r0]
  · rsimp; simp [rdi, rsi, rdx, r8, r1, r0]
  · intro k hk
    rw [x_block_all (is := [addi rsi 48, addi rdi 64, subi rdx 48]) (by decide), (k1 k hk).1, (k0 k hk).1]
  · apply avxRegs_of _ hA
    intro k hk
    have hy : (isa.runBlock [addi rsi 48, addi rdi 64, subi rdx 48] s2).y = s2.y := rfl
    rw [x_block_all (is := [addi rsi 48, addi rdi 64, subi rdx 48]) (by decide), hy, (k1 k hk).1, (k0 k hk).1,
      (k1 k hk).2, (k0 k hk).2]
    exact ⟨rfl, rfl⟩

def encAvxSetup : List Instr := [mov r8 rdi] ++ encAvxConsts

theorem enc_avx_setup (s₀ : State) : AvxRegs (isa.runBlock encAvxSetup s₀) := by
  constructor <;> constructor <;> simp [encAvxSetup, encAvxConsts, Isa.runBlock, isa_step, step, ySt, State.setR]

theorem vzu_inv (s₀ s : State) (j : Nat) (h : EncInv s₀ j s ∧ AvxRegs s) :
    EncInv s₀ j (isa.runBlock [vzeroupper] s) ∧ EncRegs (isa.runBlock [vzeroupper] s) := by
  obtain ⟨hI, hA⟩ := h
  exact ⟨⟨hI.mod3, hI.le, hI.di, hI.si, hI.dx, hI.d8, hI.mem⟩, encRegs_of (s := s) (s' := isa.runBlock [vzeroupper] s) (fun k _ => rfl) hA.lo⟩

/-- Functional correctness of the AVX2 encoders. -/
theorem encodeAvx2With_correct (pad : Bool) (s₀ : State) (hp : EncPre pad s₀) :
    isa.Terminates (encodeAvx2With pad) s₀ (fun s' =>
      s'.r rax = BitVec.ofNat 64 (encCap pad (s₀.r rdx).toNat) ∧
      s'.mem = s₀.mem.write (s₀.r rdi) (enc pad (s₀.mem.read (s₀.r rsi) (s₀.r rdx).toNat))) := by
  have hn := (s₀.r rdx).isLt
  apply Isa.seq_rule (EncDone pad s₀) _ (fun s h => Isa.block_rule (enc_final pad s₀ s h))
  apply Isa.seq_rule (fun s => EncInv s₀ 0 s ∧ AvxRegs s)
  · apply Isa.block_rule
    refine ⟨?_, enc_avx_setup s₀⟩
    apply enc_init <;> simp [encAvxConsts, Isa.runBlock, isa_step, step, State.setR, rdi, rsi, rdx, r8]
  · rintro s₁ ⟨h₁, hA₁⟩
    apply Isa.seq_rule (fun s => ∃ j, EncInv s₀ j s ∧ AvxRegs s)
    · refine (Isa.while_rule (M := isa) (fun k t => EncInv s₀ (48 * k) t ∧ AvxRegs t) ((s₀.r rdx).toNat + 1)
        ?_ ?_ 0 s₁ (by simpa using And.intro h₁ hA₁)).mono ?_
      · rintro k s ⟨hI, -⟩ ht
        rw [test_geu (by omega) (by omega) hI.dx] at ht; simp at ht; have := hI.le; omega
      · rintro k s ⟨hI, hA⟩ ht
        rw [test_geu (by omega) (by omega) hI.dx] at ht; simp at ht
        apply Isa.block_rule
        have hle := hI.le; have hm3 := hI.mod3
        have hsrc := hp.src; have hdst := hp.dst; have hdj := hp.disj
        have hcap := encCap_ge pad (s₀.r rdx).toNat
        have hsi : (s.r rsi).toNat = (s₀.r rsi).toNat + 48 * k := by
          rw [hI.si, toNat_add_of_lt (by omega)]
        have hdi : (s.r rdi).toNat = (s₀.r rdi).toNat + 48 * k / 3 * 4 := by
          rw [hI.di, toNat_add_of_lt (by omega)]
        obtain ⟨hS, hA'⟩ := avx_step s hA (by omega) (by omega) (by omega)
        have := enc_advance hp hI (by omega) (by omega) hS
        exact ⟨by rwa [show 48 * (k + 1) = 48 * k + 48 by omega], hA'⟩
      · rintro s ⟨k, hk, _⟩; exact ⟨_, hk⟩
    · rintro s ⟨j, hj⟩
      apply Isa.seq_rule (fun s => ∃ j, EncInv s₀ j s ∧ EncRegs s)
      · exact Isa.block_rule ⟨j, vzu_inv s₀ s j hj⟩
      · intro s h; exact enc_sse_part pad s₀ hp s h

/-- `vb64_encode_avx2`. -/
theorem encodeAvx2_correct (s₀ : State) (hp : EncPre true s₀) :
    isa.Terminates encodeAvx2 s₀ (fun s' =>
      s'.r rax = BitVec.ofNat 64 (encCap true (s₀.r rdx).toNat) ∧
      s'.mem = s₀.mem.write (s₀.r rdi) (VB64.encode (s₀.mem.read (s₀.r rsi) (s₀.r rdx).toNat))) :=
  encodeAvx2With_correct true s₀ hp

/-- `vb64url_encode_avx2`. -/
theorem encodeRawAvx2_correct (s₀ : State) (hp : EncPre false s₀) :
    isa.Terminates encodeRawAvx2 s₀ (fun s' =>
      s'.r rax = BitVec.ofNat 64 (encCap false (s₀.r rdx).toNat) ∧
      s'.mem = s₀.mem.write (s₀.r rdi) (VB64.encodeRaw (s₀.mem.read (s₀.r rsi) (s₀.r rdx).toNat))) :=
  encodeAvx2With_correct false s₀ hp

end VB64.X86
