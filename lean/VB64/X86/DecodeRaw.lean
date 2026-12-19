import VB64.X86.DecodeAvx

/-! # x86-64 decode without padding

The loops are those of the padded decoders. Only the last one to three chars
differ, and all three implementations share that code. -/

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace VB64.X86
open Instr

variable [A : Alphabet]

/-! ## The leftover chars -/

def twoChars : List Instr := [xor rax rax] ++ decChar 0 ++ decChar 1
def threeChars : List Instr := twoChars ++ decChar 2

def twoFin : List Instr :=
  [mov r10 rax, shri r10 4, stb rdi 0 r10, shri rax 24, movq 5 rax, por 6 5, addi rdi 1]
def threeFin : List Instr :=
  [mov r10 rax, shri r10 10, stb rdi 0 r10, mov r10 rax, shri r10 2, stb rdi 1 r10,
   shri rax 24, movq 5 rax, por 6 5, addi rdi 2]

theorem decTwo_split : decTwo = twoChars ++ checkZero 4 ++ twoFin := rfl
theorem decThree_split : decThree = threeChars ++ checkZero 2 ++ threeFin := rfl

section
set_option maxRecDepth 100000

theorem twoChars_r (s : State) (r : Reg) (hr : r ∉ [rax, rcx, r10, r11]) :
    (isa.runBlock twoChars s).r r = s.r r := r_block _ (by decide_alphabet) s r hr
theorem twoChars_x (s : State) : (isa.runBlock twoChars s).x = s.x := x_block_all (by decide_alphabet) s
theorem twoChars_mem (s : State) : (isa.runBlock twoChars s).mem = s.mem := mem_block (by decide_alphabet) s
theorem threeChars_r (s : State) (r : Reg) (hr : r ∉ [rax, rcx, r10, r11]) :
    (isa.runBlock threeChars s).r r = s.r r := r_block _ (by decide_alphabet) s r hr
theorem threeChars_x (s : State) : (isa.runBlock threeChars s).x = s.x := x_block_all (by decide_alphabet) s
theorem threeChars_mem (s : State) : (isa.runBlock threeChars s).mem = s.mem := mem_block (by decide_alphabet) s

theorem twoChars_rax (s : State) : (isa.runBlock twoChars s).r rax =
    dstep (dstep 0 (cw (dchr s 0))) (cw (dchr s 1)) := by
  simp only [twoChars]
  repeat rw [Isa.runBlock_append]
  have a0 : (isa.runBlock [xor rax rax] s).r rax = 0 := by rsimp <;> simp [rax]
  have m0 : (isa.runBlock [xor rax rax] s).mem = s.mem := by rsimp
  have r0 : (isa.runBlock [xor rax rax] s).r rsi = s.r rsi := by rsimp <;> simp [rax, rsi]
  generalize isa.runBlock [xor rax rax] s = s0 at a0 m0 r0
  have k : dchr (isa.runBlock (decChar 0) s0) = dchr s0 := by
    funext j; simp only [dchr, decChar_mem, decChar_r s0 0 rsi (by decide)]
  rw [decChar_rax', k, decChar_rax', a0]
  simp only [dchr, m0, r0]

theorem threeChars_rax (s : State) : (isa.runBlock threeChars s).r rax =
    dstep (dstep (dstep 0 (cw (dchr s 0))) (cw (dchr s 1))) (cw (dchr s 2)) := by
  simp only [threeChars]
  rw [Isa.runBlock_append, decChar_rax', twoChars_rax]
  simp only [dchr, twoChars_mem, twoChars_r s rsi (by decide)]
end

theorem checkZero_x6 (t : State) (bits : Nat) : (isa.runBlock (checkZero bits) t).x 6 =
    lane (· ||| ·) (t.x 6) (movqV (t.r rax &&& BitVec.ofNat 64 (2 ^ bits - 1))) := by
  simp only [checkZero]; rsimp <;> simp [rax, r10] <;> rfl
theorem checkZero_r (t : State) (bits : Nat) (r : Reg) (hr : r ∉ [r10]) :
    (isa.runBlock (checkZero bits) t).r r = t.r r :=
  r_block _ (by simp [checkZero, rIn, writesR, r10]) t r hr
theorem checkZero_mem (t : State) (bits : Nat) : (isa.runBlock (checkZero bits) t).mem = t.mem :=
  mem_block (by simp [checkZero, noStore]) t
theorem checkZero_x (t : State) (bits : Nat) (j : X) (hj : j ∉ [5, 6]) :
    (isa.runBlock (checkZero bits) t).x j = t.x j :=
  x_block _ (by simp [checkZero, xIn, writesX]) t j hj

theorem twoFin_mem (t : State) :
    (isa.runBlock twoFin t).mem = t.mem.write (t.r rdi) [(t.r rax >>> 4).extractLsb' 0 8] := by
  simp only [twoFin]; rsimp; simp only [rdi, rax, r10, leBytes_one, add_ofNat_zero]; simp
theorem twoFin_x6 (t : State) : (isa.runBlock twoFin t).x 6 = lane (· ||| ·) (t.x 6) (movqV (t.r rax >>> 24)) := by
  simp only [twoFin]; rsimp <;> simp [rax, r10, rdi] <;> rfl
theorem twoFin_rdi (t : State) : (isa.runBlock twoFin t).r rdi = t.r rdi + BitVec.ofNat 64 1 := by
  simp only [twoFin]; rsimp <;> simp [rax, r10, rdi]
theorem twoFin_r (t : State) (r : Reg) (hr : r ∉ [rax, r10, rdi]) : (isa.runBlock twoFin t).r r = t.r r :=
  r_block _ (by decide) t r hr

theorem threeFin_mem (t : State) : (isa.runBlock threeFin t).mem = t.mem.write (t.r rdi)
    [(t.r rax >>> 10).extractLsb' 0 8, (t.r rax >>> 2).extractLsb' 0 8] := by
  simp only [threeFin]; rsimp; simp only [rdi, rax, r10, leBytes_one, add_ofNat_zero]; simp; rw [write2]
theorem threeFin_x6 (t : State) :
    (isa.runBlock threeFin t).x 6 = lane (· ||| ·) (t.x 6) (movqV (t.r rax >>> 24)) := by
  simp only [threeFin]; rsimp <;> simp [rax, r10, rdi] <;> rfl
theorem threeFin_rdi (t : State) : (isa.runBlock threeFin t).r rdi = t.r rdi + BitVec.ofNat 64 2 := by
  simp only [threeFin]; rsimp <;> simp [rax, r10, rdi]
theorem threeFin_r (t : State) (r : Reg) (hr : r ∉ [rax, r10, rdi]) : (isa.runBlock threeFin t).r r = t.r r :=
  r_block _ (by decide) t r hr

theorem two_bits (b0 b1 : Bool) (q0 q1 : BitVec 6) :
    let g := dstep (dstep 0 (cwOf b0 q0)) (cwOf b1 q1)
    [(g >>> 4).extractLsb' 0 8] = (bytesOf (qOf b0 q0 ++ qOf b1 q1 ++ (0 : BitVec 6) ++ (0 : BitVec 6))).take 1 ∧
    ((g &&& 15 = 0 ∧ g >>> 24 = 0) ↔ (b0 && b1 && decide ((qOf b1 q1).extractLsb' 0 4 = 0)) = true) := by
  simp only [bytesOf, List.take, List.cons.injEq, and_true, dstep, cwOf, qOf, flagBit]
  cases b0 <;> cases b1 <;>
    simp only [if_true, if_false, Bool.false_eq_true, Bool.and_true, Bool.and_false, Bool.true_and,
      Bool.false_and, iff_false, decide_eq_true_eq] <;>
    refine ⟨by bv_decide, ?_⟩ <;> bv_decide

theorem three_bits (b0 b1 b2 : Bool) (q0 q1 q2 : BitVec 6) :
    let g := dstep (dstep (dstep 0 (cwOf b0 q0)) (cwOf b1 q1)) (cwOf b2 q2)
    [(g >>> 10).extractLsb' 0 8, (g >>> 2).extractLsb' 0 8] =
      (bytesOf (qOf b0 q0 ++ qOf b1 q1 ++ qOf b2 q2 ++ (0 : BitVec 6))).take 2 ∧
    ((g &&& 3 = 0 ∧ g >>> 24 = 0) ↔ (b0 && b1 && b2 && decide ((qOf b2 q2).extractLsb' 0 2 = 0)) = true) := by
  simp only [bytesOf, List.take, List.cons.injEq, and_true, dstep, cwOf, qOf, flagBit]
  cases b0 <;> cases b1 <;> cases b2 <;>
    simp only [if_true, if_false, Bool.false_eq_true, Bool.and_true, Bool.and_false, Bool.true_and,
      Bool.false_and, iff_false, decide_eq_true_eq] <;>
    refine ⟨⟨by bv_decide, by bv_decide⟩, ?_⟩ <;> bv_decide

/-- What the code for the leftover chars does: it writes `out`, and raises an
    error exactly when `ok` is false. -/
structure RawStep (out : List Byte) (ok : Bool) (s s' : State) : Prop where
  mem : s'.mem = s.mem.write (s.r rdi) out
  err : errOf s' ↔ errOf s ∨ ok = false
  di : s'.r rdi = s.r rdi + BitVec.ofNat 64 out.length
  d8 : s'.r r8 = s.r r8
  d9 : s'.r r9 = s.r r9

theorem two_step (s : State) : RawStep (two (dchr s 0) (dchr s 1))
    (qok (dchr s 0) && qok (dchr s 1) && decide ((qval (dchr s 1)).extractLsb' 0 4 = 0)) s
    (isa.runBlock decTwo s) := by
  rw [decTwo_split, Isa.runBlock_append, Isa.runBlock_append]
  have qa := twoChars_rax s; have qr := twoChars_r s; have qx := twoChars_x s; have qm := twoChars_mem s
  generalize isa.runBlock twoChars s = t at qa qr qx qm
  have c6 := checkZero_x6 t 4; have cr := checkZero_r t 4; have cm := checkZero_mem t 4
  generalize isa.runBlock (checkZero 4) t = u at c6 cr cm
  obtain ⟨hb, he⟩ := two_bits (qok (dchr s 0)) (qok (dchr s 1)) (qval (dchr s 0)) (qval (dchr s 1))
  rw [← cw_eq, ← cw_eq, qOf_eq, qOf_eq] at hb
  rw [← cw_eq, ← cw_eq, qOf_eq] at he
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [twoFin_mem, cm, qm, cr rdi (by decide), qr rdi (by decide), cr rax (by decide), qa, hb, two, quadBytes, qval_pad]
  · unfold errOf
    rw [twoFin_x6, por_ne, movq_ne, c6, por_ne, movq_ne, cr rax (by decide), qa, qx, ← Bool.not_eq_true, ← he]
    show ((_ ∨ ¬(_ &&& 15 = 0)) ∨ _) ↔ _
    rw [or_assoc, Classical.not_and_iff_not_or_not]
  · rw [twoFin_rdi, cr rdi (by decide), qr rdi (by decide)]; rfl
  · rw [twoFin_r _ _ (by decide), cr r8 (by decide), qr r8 (by decide)]
  · rw [twoFin_r _ _ (by decide), cr r9 (by decide), qr r9 (by decide)]

theorem three_step (s : State) : RawStep (three (dchr s 0) (dchr s 1) (dchr s 2))
    (qok (dchr s 0) && qok (dchr s 1) && qok (dchr s 2) && decide ((qval (dchr s 2)).extractLsb' 0 2 = 0)) s
    (isa.runBlock decThree s) := by
  rw [decThree_split, Isa.runBlock_append, Isa.runBlock_append]
  have qa := threeChars_rax s; have qr := threeChars_r s; have qx := threeChars_x s; have qm := threeChars_mem s
  generalize isa.runBlock threeChars s = t at qa qr qx qm
  have c6 := checkZero_x6 t 2; have cr := checkZero_r t 2; have cm := checkZero_mem t 2
  generalize isa.runBlock (checkZero 2) t = u at c6 cr cm
  obtain ⟨hb, he⟩ := three_bits (qok (dchr s 0)) (qok (dchr s 1)) (qok (dchr s 2)) (qval (dchr s 0))
    (qval (dchr s 1)) (qval (dchr s 2))
  rw [← cw_eq, ← cw_eq, ← cw_eq, qOf_eq, qOf_eq, qOf_eq] at hb
  rw [← cw_eq, ← cw_eq, ← cw_eq, qOf_eq] at he
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [threeFin_mem, cm, qm, cr rdi (by decide), qr rdi (by decide), cr rax (by decide), qa, hb, three, quadBytes,
      qval_pad]
  · unfold errOf
    rw [threeFin_x6, por_ne, movq_ne, c6, por_ne, movq_ne, cr rax (by decide), qa, qx, ← Bool.not_eq_true, ← he]
    show ((_ ∨ ¬(_ &&& 3 = 0)) ∨ _) ↔ _
    rw [or_assoc, Classical.not_and_iff_not_or_not]
  · rw [threeFin_rdi, cr rdi (by decide), qr rdi (by decide)]; rfl
  · rw [threeFin_r _ _ (by decide), cr r8 (by decide), qr r8 (by decide)]
  · rw [threeFin_r _ _ (by decide), cr r9 (by decide), qr r9 (by decide)]

theorem one_step (s : State) : RawStep [] false s (isa.runBlock decBad s) := by
  have br : ∀ r, r ∉ [rax] → (isa.runBlock decBad s).r r = s.r r := fun r hr => r_block _ (by decide) s r hr
  have b6 : (isa.runBlock decBad s).x 6 = lane (· ||| ·) (s.x 6) (movqV 1) := by
    simp only [decBad]; rsimp <;> simp [rax] <;> rfl
  refine ⟨by rw [mem_block (is := decBad) (by decide), Mem.write_nil], ?_, by simp [br rdi (by decide)],
    br r8 (by decide), br r9 (by decide)⟩
  unfold errOf
  rw [b6, por_ne, movq_ne]; simp

theorem zero_step (s : State) : RawStep [] true s (isa.runBlock [] s) :=
  ⟨by simp [Isa.runBlock, Mem.write_nil], by simp [Isa.runBlock], by simp [Isa.runBlock], rfl, rfl⟩

/-! ## Finishing -/

/-- `DecInv` for the raw decoders, which also need that no pad was counted. -/
def RawInv (s₀ : State) (j : Nat) (W : List Byte) (s : State) : Prop := DecInv 0 s₀ j W s ∧ s.r r9 = 0

theorem raw_finish {s₀ s s' : State} {j : Nat} {W t out : List Byte} {ok : Bool} (hp : DecPre false s₀)
    (hI : RawInv s₀ j W s) (hj : j + t.length = (s₀.r rdx).toNat) (ht : t.length < 4)
    (hr : s.mem.read (s.r rsi) t.length = t) (hd : VB64.decodeRaw t = if ok then some out else none)
    (hl : out.length = t.length - 1) (hS : RawStep out ok s s') : FinalPre false s₀ s' := by
  obtain ⟨hI, h9⟩ := hI
  have hn := (s₀.r rdx).isLt
  have hm := hI.mod4
  have hcap : decCap false (s₀.r rdx).toNat = (s₀.r rdx).toNat / 4 * 3 + ((s₀.r rdx).toNat % 4 - 1) := rfl
  have hrd := dec_read hp hI (c := t.length) (by omega)
  rw [hr, List.take_of_length_le (by simp; omega)] at hrd
  have hsplit : dinp s₀ = (dinp s₀).take j ++ t := by
    conv => lhs; rw [← List.take_append_drop j (dinp s₀), ← hrd]
  have hdec := decodeRaw_split ((dinp s₀).take j) t (by simp; omega)
  rw [← hsplit, hd] at hdec
  refine ⟨W ++ out, ?_, ?_, ?_, ?_⟩
  · rw [List.length_append, hI.wlen]; omega
  · rw [hS.mem, hI.di, hI.mem, ← hI.wlen, Mem.write_append]
    rw [hI.wlen]; have := hp.dst; omega
  · rw [hS.d8, hI.d8]
  · rw [show dec false (dinp s₀) = VB64.decodeRaw (dinp s₀) from rfl, hdec]
    cases hall : ((dinp s₀).take j).all qok
    · simp only [if_false, Bool.false_eq_true]
      exact hS.err.mpr (Or.inl (hI.err.mpr hall))
    · simp only [if_true]
      have hok : ¬errOf s := fun h => by have := hI.err.mp h; simp [hall] at this
      cases ok
      · simp only [Bool.false_eq_true, if_false, Option.map_none]
        exact hS.err.mpr (Or.inr rfl)
      · simp only [if_true, Option.map_some]
        refine ⟨by rw [hI.wok hall]; exact List.prefix_refl _, fun h => ?_, ?_⟩
        · rcases hS.err.mp h with h | h
          · exact hok h
          · cases h
        · rw [hS.di, hS.d8, hS.d9, h9, hI.di, hI.d8, List.length_append, decodeBody_length, List.length_take,
            Nat.min_eq_left (by simp; omega), ← ofNat_add_ofNat]
          generalize BitVec.ofNat 64 (j / 4 * 3) = a
          generalize BitVec.ofNat 64 out.length = b
          generalize s₀.r rdi = d
          bv_decide

theorem read3 (s : State) : s.mem.read (s.r rsi) 3 = [dchr s 0, dchr s 1, dchr s 2] := by
  simp [Mem.read, List.ofFn_succ, dchr]
theorem read2 (s : State) : s.mem.read (s.r rsi) 2 = [dchr s 0, dchr s 1] := by
  simp [Mem.read, List.ofFn_succ, dchr]
theorem read1 (s : State) : s.mem.read (s.r rsi) 1 = [dchr s 0] := by
  simp [Mem.read, List.ofFn_succ, dchr]

theorem dec_raw_part {s₀ : State} (hp : DecPre false s₀) (s : State) (h : ∃ j W, RawInv s₀ j W s) :
    isa.Terminates decRawPart s (FinalPre false s₀) := by
  have hn := (s₀.r rdx).isLt
  obtain ⟨j, W, hI, h9⟩ := h
  apply Isa.seq_rule (fun s => ∃ j W, RawInv s₀ j W s ∧ (s₀.r rdx).toNat - j < 4)
  · refine (Isa.while_rule (M := isa) (fun k s => ∃ W, RawInv s₀ (j + 4 * k) W s) ((s₀.r rdx).toNat + 1) ?_ ?_ 0 s
      ⟨W, by simpa using hI, h9⟩).mono ?_
    · rintro k s ⟨W, hI, -⟩ ht
      rw [test_geu (by omega) (by omega) hI.dx] at ht; simp at ht; have := hI.le; omega
    · rintro k s ⟨W, hI, h9⟩ ht
      rw [test_geu (by omega) (by omega) hI.dx] at ht; simp at ht
      apply Isa.block_rule
      have hS := dscalar_step s
      have := scalar_advance hp hI (by have := hI.le; omega) hS
      rw [show j + 4 * k + 4 = j + 4 * (k + 1) by omega] at this
      exact ⟨_, this, by rw [hS.d9, h9]⟩
    · rintro s ⟨k, ⟨W, hk⟩, ht⟩
      refine ⟨_, _, hk, ?_⟩
      rw [test_geu (by omega) (by have := hk.1.le; omega) hk.1.dx] at ht; simp at ht; exact ht
  rintro s ⟨j, W, hI, hlt⟩
  have hle := hI.1.le
  have finish := fun {t out ok s'} (hj : j + t.length = (s₀.r rdx).toNat) =>
    raw_finish (t := t) (out := out) (ok := ok) (s' := s') hp hI hj
  apply Isa.ite_rule <;> intro h3 <;> rw [test_eqi (by omega) (by omega) hI.1.dx] at h3 <;> simp at h3
  · apply Isa.block_rule
    exact finish (t := [dchr s 0, dchr s 1, dchr s 2]) (by simp; omega) (by simp) (read3 s)
      (decodeRaw_three_eq _ _ _) (by simp [three]) (three_step s)
  apply Isa.ite_rule <;> intro h2 <;> rw [test_eqi (by omega) (by omega) hI.1.dx] at h2 <;> simp at h2
  · apply Isa.block_rule
    exact finish (t := [dchr s 0, dchr s 1]) (by simp; omega) (by simp) (read2 s)
      (decodeRaw_two_eq _ _) (by simp [two]) (two_step s)
  apply Isa.ite_rule <;> intro h1 <;> rw [test_eqi (by omega) (by omega) hI.1.dx] at h1 <;> simp at h1
  · apply Isa.block_rule
    exact finish (t := [dchr s 0]) (by simp; omega) (by simp) (read1 s) rfl rfl (one_step s)
  · apply Isa.block_rule
    exact finish (t := []) (by simp; omega) (by simp) (by simp [Mem.read]) rfl rfl (zero_step s)

/-! ## The whole functions -/

/-- The contract of the raw decoders. It is that of `decodeWith_correct`, but
    the capacity is now exactly the length that valid input decodes to. -/
abbrev RawPost (s₀ s' : State) : Prop :=
  ∃ W : List Byte, W.length ≤ decCap false (s₀.r rdx).toNat ∧ s'.mem = s₀.mem.write (s₀.r rdi) W ∧
    match VB64.decodeRaw (s₀.mem.read (s₀.r rsi) (s₀.r rdx).toNat) with
    | some out => out <+: W ∧ s'.r rax = BitVec.ofNat 64 out.length
    | none => s'.r rax = BitVec.allOnes 64

theorem decodeRawWith_correct (main : P) (s₀ : State)
    (hmain : ∀ s, RawInv s₀ 0 [] s → isa.Terminates main s (FinalPre false s₀)) :
    isa.Terminates (decodeRawWith main) s₀ (RawPost s₀) := by
  apply Isa.seq_rule (FinalPre false s₀) _ (fun s h => Isa.block_rule (final_ok h))
  obtain ⟨e2, e7, e6, e8, e9, ex, em⟩ := setup_facts s₀
  apply Isa.seq_rule (fun s => s = isa.runBlock decSetup s₀) (Isa.block_rule rfl)
  rintro s rfl
  exact hmain _ ⟨dec_init (Nat.zero_le _) (fun h => absurd rfl h) e2 e7 e6 e8 ex em, e9⟩

/-- `vb64url_decode_x64`, with the URL-safe alphabet. -/
theorem decodeRawScalar_correct (s₀ : State) (hp : DecPre false s₀) :
    isa.Terminates decodeRawScalar s₀ (RawPost s₀) :=
  decodeRawWith_correct _ s₀ (fun s h => dec_raw_part hp s ⟨0, [], h⟩)

theorem raw_sse_part {s₀ : State} (hp : DecPre false s₀) (s₁ : State) (h : ∃ j W, RawInv s₀ j W s₁ ∧ DRegs s₁) :
    isa.Terminates (.seq (.while (.geu rdx 16) (.block decSseBody)) decRawPart) s₁ (FinalPre false s₀) := by
  have hn := (s₀.r rdx).isLt
  obtain ⟨j, W, h₁, hR₁⟩ := h
  apply Isa.seq_rule (fun s => ∃ j W, RawInv s₀ j W s) _ (fun s h => dec_raw_part hp s h)
  refine (Isa.while_rule (M := isa) (fun k t => (∃ W, RawInv s₀ (j + 16 * k) W t) ∧ DRegs t) ((s₀.r rdx).toNat + 1)
    ?_ ?_ 0 s₁ ⟨⟨W, by simpa using h₁⟩, hR₁⟩).mono ?_
  · rintro k s ⟨⟨W, hI, -⟩, -⟩ ht
    rw [test_geu (by omega) (by omega) hI.dx] at ht; simp at ht; have := hI.le; omega
  · rintro k s ⟨⟨W, hI, h9⟩, hR⟩ ht
    rw [test_geu (by omega) (by omega) hI.dx] at ht; simp at ht
    apply Isa.block_rule
    have hS := dsse_step s hR
    obtain ⟨W', hI'⟩ := sse_advance hp hI (by have := hI.le; omega) hS
    rw [show j + 16 * k + 16 = j + 16 * (k + 1) by omega] at hI'
    exact ⟨⟨W', hI', by rw [hS.d9, h9]⟩, dregs_of hS.xk hR⟩
  · rintro s ⟨k, ⟨⟨W, hk⟩, -⟩, -⟩; exact ⟨_, _, hk⟩

/-- `vb64url_decode_ssse3`, with the URL-safe alphabet. -/
theorem decodeRawSsse3_correct (s₀ : State) (hp : DecPre false s₀) :
    isa.Terminates decodeRawSsse3 s₀ (RawPost s₀) := by
  apply decodeRawWith_correct
  rintro s₁ ⟨h₁, h9⟩
  apply Isa.seq_rule (fun t => RawInv s₀ 0 [] t ∧ DRegs t)
  · apply Isa.block_rule
    have hr : ∀ r, (isa.runBlock decConsts s₁).r r = s₁.r r := fun r => r_block [] (by decide_alphabet) s₁ r (by simp)
    exact ⟨⟨decInv_frame hr (mem_block (by decide_alphabet) s₁)
      (x_block [7, 8, 9, 10, 11, 12, 13, 14] (by decide_alphabet) s₁ 6 (by decide)) h₁, by rw [hr, h9]⟩,
      decConsts_regs s₁⟩
  rintro s₂ ⟨h₂, hR₂⟩
  exact raw_sse_part hp s₂ ⟨0, [], h₂, hR₂⟩

theorem decAvxBody_r9 (s : State) : (isa.runBlock decAvxBody s).r r9 = s.r r9 :=
  r_block [rsi, rdi, rdx] (by decide_alphabet) s r9 (by decide)

/-- `vb64url_decode_avx2`, with the URL-safe alphabet. -/
theorem decodeRawAvx2_correct (s₀ : State) (hp : DecPre false s₀) :
    isa.Terminates decodeRawAvx2 s₀ (RawPost s₀) := by
  have hn := (s₀.r rdx).isLt
  apply decodeRawWith_correct
  rintro s₁ ⟨h₁, h9⟩
  apply Isa.seq_rule (fun t => RawInv s₀ 0 [] (foldSt t) ∧ DRegs t ∧ DRegs (ySt t))
  · apply Isa.block_rule
    obtain ⟨a, b, c⟩ := davx_consts h₁
    exact ⟨⟨a, by
      show (isa.runBlock decAvxConsts s₁).r r9 = 0
      rw [r_block [] (is := decAvxConsts) (by decide_alphabet) s₁ r9 (by simp), h9]⟩, b, c⟩
  rintro s₂ ⟨h₂, hR₂, hRy₂⟩
  apply Isa.seq_rule (fun t => ∃ j W, RawInv s₀ j W (foldSt t) ∧ DRegs t)
  · refine (Isa.while_rule (M := isa) (fun k t => (∃ W, RawInv s₀ (32 * k) W (foldSt t)) ∧ DRegs t ∧ DRegs (ySt t))
      ((s₀.r rdx).toNat + 1) ?_ ?_ 0 s₂ ⟨⟨[], by simpa using h₂⟩, hR₂, hRy₂⟩).mono ?_
    · rintro k s ⟨⟨W, hI, -⟩, -⟩ ht
      rw [test_geu (by omega) (by omega) (show s.r rdx = _ from hI.dx)] at ht; simp at ht; have := hI.le; omega
    · rintro k s ⟨⟨W, hI, h9⟩, hR, hRy⟩ ht
      rw [test_geu (by omega) (by omega) (show s.r rdx = _ from hI.dx)] at ht; simp at ht
      apply Isa.block_rule
      have hS := davx_step s hR hRy
      obtain ⟨W', hI'⟩ := avx_advance hp hI (by have := hI.le; omega) hS
      rw [show 32 * k + 32 = 32 * (k + 1) by omega] at hI'
      exact ⟨⟨W', hI', (decAvxBody_r9 s).trans h9⟩, dregs_of (fun k hk => (hS.xk k hk).1) hR,
        dregs_of (s := ySt s) (s' := ySt (isa.runBlock decAvxBody s)) (fun k hk => (hS.xk k hk).2) hRy⟩
    · rintro s ⟨k, ⟨⟨W, hk⟩, hR, -⟩, -⟩; exact ⟨_, _, hk, hR⟩
  rintro s₃ ⟨j, W, ⟨h₃, h9₃⟩, hR₃⟩
  apply Isa.seq_rule (fun t => ∃ j W, RawInv s₀ j W t ∧ DRegs t)
  · apply Isa.block_rule
    obtain ⟨a, b⟩ := davx_fold h₃ hR₃
    exact ⟨j, W, ⟨a, (r_block (is := decAvxFold) [] (by decide) s₃ r9 (by simp)).trans h9₃⟩, b⟩
  intro s h; exact raw_sse_part hp s h

end VB64.X86
