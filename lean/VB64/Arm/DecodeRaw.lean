import VB64.Arm.DecodeMain

/-! # AArch64 decode without padding

The loops are those of `decode`. Only the last one to three chars differ. -/

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace VB64.Arm
open Instr

variable [A : Alphabet]

/-! ## The leftover chars -/

/-- The state after `[movz 17 0]` and some plain `decChar`s: group `g`, error mask `e`. -/
structure Chars (g e : BitVec 64) (s s' : State) : Prop where
  x17 : s'.x 17 = g
  x6 : s'.x 6 = s.x 6 ||| e
  x : ∀ r : Reg, r ∉ [5, 6, 7, 8, 9, 10, 11, 17] → s'.x r = s.x r
  mem : s'.mem = s.mem
  v : s'.v = s.v

def group2 (c0 c1 : Byte) : BitVec 64 :=
  ((0 : BitVec 64) <<< 6 ||| (qval c0).setWidth 64) <<< 6 ||| (qval c1).setWidth 64
def group3 (c0 c1 c2 : Byte) : BitVec 64 := group2 c0 c1 <<< 6 ||| (qval c2).setWidth 64

theorem chars_zero (s : State) : Chars 0 0 s (isa.runBlock [movz 17 0] s) :=
  ⟨by simp [Isa.runBlock, isa, step], by simp [Isa.runBlock, isa, step, State.setX],
   fun r hr => x_block_set [17] (by decide) s r (by simp at hr ⊢; exact hr.2.2.2.2.2.2.2), rfl, rfl⟩

theorem Chars.next {g e : BitVec 64} {s s1 : State} (h : Chars g e s s1) (k : Nat) :
    Chars (g <<< 6 ||| (qval (chr s k)).setWidth 64) (e ||| clsErr (chr s k)) s
      (isa.runBlock (decChar k) s1) := by
  have h1 := decChar_step s1 k
  have hc : chr s1 k = chr s k := by simp only [chr, h.mem, h.x 1 (by decide)]
  rw [hc] at h1
  exact ⟨by rw [h1.x17, h.x17], by rw [h1.x6, h.x6, BitVec.or_assoc],
    fun r hr => by rw [h1.x r hr, h.x r hr], by rw [h1.mem, h.mem], by rw [h1.v, h.v]⟩

/-- What the code for the leftover chars does: it writes `out`, and leaves the
    error register zero only if it was zero before and `ok` holds. -/
structure RawStep (out : List Byte) (ok : Bool) (s s' : State) : Prop where
  mem : s'.mem = s.mem.write (s.x 0) out
  x6 : s'.x 6 = 0 ↔ s.x 6 = 0 ∧ ok = true
  x0 : s'.x 0 = s.x 0 + BitVec.ofNat 64 out.length
  x : ∀ r : Reg, r ∉ [0, 5, 6, 7, 8, 9, 10, 11, 17] → s'.x r = s.x r
  v : s'.v = s.v

def twoFin : List Instr := [andm 9 17 4, orr 6 6 9, lsri 9 17 4, strb 9 0 0, addi 0 0 1]
def threeFin : List Instr :=
  [andm 9 17 2, orr 6 6 9, lsri 9 17 10, strb 9 0 0, lsri 9 17 2, strb 9 0 1, addi 0 0 2]

theorem decTwo_split : decTwo = [movz 17 0] ++ decChar 0 ++ decChar 1 ++ twoFin := by
  simp [decTwo, twoFin]
theorem decThree_split : decThree = [movz 17 0] ++ decChar 0 ++ decChar 1 ++ decChar 2 ++ threeFin := by
  simp [decThree, threeFin]

theorem two_bytes (c0 c1 : Byte) : leBytes (group2 c0 c1 >>> 4) 1 = two c0 c1 := by
  simp only [two, quadBytes, qval_pad, group2, bytesOf, List.take, leBytes, List.ofFn_succ, List.ofFn_zero,
    List.cons.injEq, and_true]
  bv_decide

theorem three_bytes (c0 c1 c2 : Byte) :
    leBytes (group3 c0 c1 c2 >>> 10) 1 ++ leBytes (group3 c0 c1 c2 >>> 2) 1 = three c0 c1 c2 := by
  simp only [three, quadBytes, qval_pad, group3, group2, bytesOf, List.take, leBytes, List.ofFn_succ,
    List.ofFn_zero, List.cons_append, List.nil_append, List.cons.injEq, and_true]
  refine ⟨?_, ?_⟩ <;> bv_decide

theorem two_low (c0 c1 : Byte) : group2 c0 c1 &&& 15 = 0 ↔ (qval c1).extractLsb' 0 4 = 0 := by
  unfold group2; constructor <;> intro h <;> bv_decide
theorem three_low (c0 c1 c2 : Byte) : group3 c0 c1 c2 &&& 3 = 0 ↔ (qval c2).extractLsb' 0 2 = 0 := by
  unfold group3 group2; constructor <;> intro h <;> bv_decide

theorem twoFin_mem (t : State) :
    (isa.runBlock twoFin t).mem = t.mem.write (t.x 0) (leBytes (t.x 17 >>> 4) 1) := by
  simp only [twoFin]; xsimp
  simp only [step_strb_mem, step_strb_x, setX_mem, setX_x_self, setX_x_ne _ _ (by decide : (17 : Reg) ≠ 6),
    setX_x_ne _ _ (by decide : (17 : Reg) ≠ 9), setX_x_ne _ _ (by decide : (0 : Reg) ≠ 6),
    setX_x_ne _ _ (by decide : (0 : Reg) ≠ 9), BitVec.add_zero]
theorem twoFin_x6 (t : State) : (isa.runBlock twoFin t).x 6 = t.x 6 ||| (t.x 17 &&& 15) := by
  simp only [twoFin]; xsimp
  simp only [step_strb_x, setX_x_self, setX_x_ne _ _ (by decide : (6 : Reg) ≠ 0),
    setX_x_ne _ _ (by decide : (6 : Reg) ≠ 9)]; rfl
theorem twoFin_x0 (t : State) : (isa.runBlock twoFin t).x 0 = t.x 0 + BitVec.ofNat 64 1 := by
  simp only [twoFin]; xsimp
  simp only [step_strb_x, setX_x_self, setX_x_ne _ _ (by decide : (0 : Reg) ≠ 6),
    setX_x_ne _ _ (by decide : (0 : Reg) ≠ 9)]

theorem threeFin_mem (t : State) : (isa.runBlock threeFin t).mem =
    t.mem.write (t.x 0) (leBytes (t.x 17 >>> 10) 1 ++ leBytes (t.x 17 >>> 2) 1) := by
  rw [← Mem.write_append _ _ _ _ (by simp)]
  simp only [threeFin]; xsimp
  simp only [step_strb_mem, step_strb_x, setX_mem, setX_x_self, setX_x_ne _ _ (by decide : (17 : Reg) ≠ 6),
    setX_x_ne _ _ (by decide : (17 : Reg) ≠ 9), setX_x_ne _ _ (by decide : (0 : Reg) ≠ 6),
    setX_x_ne _ _ (by decide : (0 : Reg) ≠ 9), BitVec.add_zero, leBytes_length]
theorem threeFin_x6 (t : State) : (isa.runBlock threeFin t).x 6 = t.x 6 ||| (t.x 17 &&& 3) := by
  simp only [threeFin]; xsimp
  simp only [step_strb_x, setX_x_self, setX_x_ne _ _ (by decide : (6 : Reg) ≠ 0),
    setX_x_ne _ _ (by decide : (6 : Reg) ≠ 9)]; rfl
theorem threeFin_x0 (t : State) : (isa.runBlock threeFin t).x 0 = t.x 0 + BitVec.ofNat 64 2 := by
  simp only [threeFin]; xsimp
  simp only [step_strb_x, setX_x_self, setX_x_ne _ _ (by decide : (0 : Reg) ≠ 6),
    setX_x_ne _ _ (by decide : (0 : Reg) ≠ 9)]

theorem two_chars (s : State) : Chars (group2 (chr s 0) (chr s 1)) (0 ||| clsErr (chr s 0) ||| clsErr (chr s 1)) s
    (isa.runBlock (decChar 1) (isa.runBlock (decChar 0) (isa.runBlock [movz 17 0] s))) :=
  ((chars_zero s).next 0).next 1

theorem three_chars (s : State) : Chars (group3 (chr s 0) (chr s 1) (chr s 2))
    (0 ||| clsErr (chr s 0) ||| clsErr (chr s 1) ||| clsErr (chr s 2)) s
    (isa.runBlock (decChar 2) (isa.runBlock (decChar 1) (isa.runBlock (decChar 0) (isa.runBlock [movz 17 0] s)))) :=
  (two_chars s).next 2

theorem two_of_chars {s t : State}
    (h : Chars (group2 (chr s 0) (chr s 1)) (0 ||| clsErr (chr s 0) ||| clsErr (chr s 1)) s t) :
    RawStep (two (chr s 0) (chr s 1))
      (qok (chr s 0) && qok (chr s 1) && decide ((qval (chr s 1)).extractLsb' 0 4 = 0)) s
      (isa.runBlock twoFin t) := by
  have h0 := h.x 0 (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [twoFin_mem, h.x17, h0, h.mem, two_bytes]
  · rw [twoFin_x6, h.x6, h.x17]
    simp only [or_eq_zero, two_low, clsErr_zero_iff, Bool.and_eq_true, decide_eq_true_eq]
    constructor <;> intro a <;> simp_all
  · rw [twoFin_x0, h0]; rfl
  · intro r hr
    rw [x_block_set [0, 6, 9] (is := twoFin) (by decide) t r (not_mem_sub hr (by decide)),
      h.x r (not_mem_sub hr (by decide))]
  · rw [v_block (is := twoFin) (by decide) t, h.v]

theorem three_of_chars {s t : State}
    (h : Chars (group3 (chr s 0) (chr s 1) (chr s 2))
      (0 ||| clsErr (chr s 0) ||| clsErr (chr s 1) ||| clsErr (chr s 2)) s t) :
    RawStep (three (chr s 0) (chr s 1) (chr s 2))
      (qok (chr s 0) && qok (chr s 1) && qok (chr s 2) && decide ((qval (chr s 2)).extractLsb' 0 2 = 0)) s
      (isa.runBlock threeFin t) := by
  have h0 := h.x 0 (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [threeFin_mem, h.x17, h0, h.mem, three_bytes]
  · rw [threeFin_x6, h.x6, h.x17]
    simp only [or_eq_zero, three_low, clsErr_zero_iff, Bool.and_eq_true, decide_eq_true_eq]
    constructor <;> intro a <;> simp_all
  · rw [threeFin_x0, h0]; rfl
  · intro r hr
    rw [x_block_set [0, 6, 9] (is := threeFin) (by decide) t r (not_mem_sub hr (by decide)),
      h.x r (not_mem_sub hr (by decide))]
  · rw [v_block (is := threeFin) (by decide) t, h.v]

theorem two_step (s : State) : RawStep (two (chr s 0) (chr s 1))
    (qok (chr s 0) && qok (chr s 1) && decide ((qval (chr s 1)).extractLsb' 0 4 = 0)) s
    (isa.runBlock decTwo s) := by
  rw [decTwo_split]
  repeat rw [Isa.runBlock_append]
  exact two_of_chars (two_chars s)

theorem three_step (s : State) : RawStep (three (chr s 0) (chr s 1) (chr s 2))
    (qok (chr s 0) && qok (chr s 1) && qok (chr s 2) && decide ((qval (chr s 2)).extractLsb' 0 2 = 0)) s
    (isa.runBlock decThree s) := by
  rw [decThree_split]
  repeat rw [Isa.runBlock_append]
  exact three_of_chars (three_chars s)

/-! ## Finishing -/

theorem raw_finish {s₀ s s' : State} {j : Nat} {W t out : List Byte} {ok : Bool} (hp : DecPre false s₀)
    (hI : DecInv 0 s₀ j W s) (hj : j + t.length = (s₀.x 2).toNat) (ht : t.length < 4)
    (hr : s.mem.read (s.x 1) t.length = t) (hd : VB64.decodeRaw t = if ok then some out else none)
    (hl : out.length = t.length - 1) (hS : RawStep out ok s s') : FinalPre false s₀ s' := by
  have hn := (s₀.x 2).isLt
  have hm := hI.mod4
  have hcap : decCap false (s₀.x 2).toNat = (s₀.x 2).toNat / 4 * 3 + ((s₀.x 2).toNat % 4 - 1) := rfl
  have hrd := dec_read hp hI (c := t.length) (by omega)
  rw [hr, List.take_of_length_le (by simp; omega)] at hrd
  have hsplit : inp s₀ = (inp s₀).take j ++ t := by
    conv => lhs; rw [← List.take_append_drop j (inp s₀), ← hrd]
  have hdec := decodeRaw_split ((inp s₀).take j) t (by simp; omega)
  rw [← hsplit, hd] at hdec
  have herr : errOf s' ↔ errOf s ∨ ok = false := by
    unfold errOf; rw [hS.v]
    simp only [ne_eq, hS.x6]
    by_cases a : s.x 6 = 0#64 <;> cases ok <;> simp [a]
  refine ⟨W ++ out, ?_, ?_, ?_, ?_⟩
  · rw [List.length_append, hI.wlen]; omega
  · rw [hS.mem, hI.x0, hI.mem, ← hI.wlen, Mem.write_append]
    rw [hI.wlen]; have := hp.dst; omega
  · rw [hS.x 3 (by decide), hI.x3]
  · rw [show dec false (inp s₀) = VB64.decodeRaw (inp s₀) from rfl, hdec]
    cases hall : ((inp s₀).take j).all qok
    · simp only [if_false, Bool.false_eq_true]
      exact herr.mpr (Or.inl (hI.err.mpr hall))
    · simp only [if_true]
      have hok : ¬errOf s := fun h => by have := hI.err.mp h; simp [hall] at this
      cases ok
      · simp only [Bool.false_eq_true, if_false, Option.map_none]
        exact herr.mpr (Or.inr rfl)
      · simp only [if_true, Option.map_some]
        refine ⟨by rw [hI.wok hall]; exact List.prefix_refl _, fun h => ?_, ?_⟩
        · rcases herr.mp h with h | h
          · exact hok h
          · cases h
        · rw [hS.x0, hS.x 3 (by decide), hS.x 12 (by decide), hS.x 13 (by decide), hI.x0, hI.x3, hI.x12, hI.x13,
            List.length_append, decodeBody_length, List.length_take, Nat.min_eq_left (by simp; omega),
            ← ofNat_add_ofNat']
          generalize BitVec.ofNat 64 (j / 4 * 3) = a
          generalize BitVec.ofNat 64 out.length = b
          generalize s₀.x 0 = d
          bv_decide

theorem read2 (s : State) : s.mem.read (s.x 1) 2 = [chr s 0, chr s 1] := by
  simp [Mem.read, List.ofFn_succ, chr]
theorem read3 (s : State) : s.mem.read (s.x 1) 3 = [chr s 0, chr s 1, chr s 2] := by
  simp [Mem.read, List.ofFn_succ, chr]
theorem read1 (s : State) : s.mem.read (s.x 1) 1 = [chr s 0] := by
  simp [Mem.read, List.ofFn_succ, chr]

theorem one_step (s : State) : RawStep [] false s (isa.runBlock [movz 6 1] s) :=
  ⟨by simp [Isa.runBlock, isa, step, State.setX, Mem.write_nil], by simp [Isa.runBlock, isa, step, State.setX],
   by simp [Isa.runBlock, isa, step, State.setX],
   fun r hr => x_block_set [6] (by decide) s r (not_mem_sub hr (by decide)), rfl⟩

theorem zero_step (s : State) : RawStep [] true s (isa.runBlock [] s) :=
  ⟨by simp [Isa.runBlock, Mem.write_nil], by simp [Isa.runBlock], by simp [Isa.runBlock], fun _ _ => rfl, rfl⟩

/-- Functional correctness of the unpadded decoders, `vb64url_decode_neon`
    with the URL-safe alphabet. The contract is that of `decode_correct`, but
    the capacity is now exactly the length that valid input decodes to. -/
theorem decodeRaw_correct (s₀ : State) (hp : DecPre false s₀) :
    isa.Terminates decodeRaw s₀ (fun s' =>
      ∃ W : List Byte, W.length ≤ decCap false (s₀.x 2).toNat ∧ s'.mem = s₀.mem.write (s₀.x 0) W ∧
        match VB64.decodeRaw (s₀.mem.read (s₀.x 1) (s₀.x 2).toNat) with
        | some out => out <+: W ∧ s'.x 0 = BitVec.ofNat 64 out.length
        | none => s'.x 0 = BitVec.allOnes 64) := by
  have hn := (s₀.x 2).isLt
  apply Isa.seq_rule (FinalPre false s₀) _ (fun s h => Isa.block_rule (final_ok h))
  apply Isa.seq_rule (fun s => s = isa.runBlock decSetup s₀) (Isa.block_rule rfl)
  rintro s rfl
  apply Isa.seq_rule (fun s => DecInv 0 s₀ 0 [] s) (Isa.block_rule (dec_setup s₀ (Nat.zero_le _)))
  intro s₁ h₁
  apply Isa.seq_rule (fun s => ∃ j W, DecInv 0 s₀ j W s)
  · refine (Isa.while_rule (fun k s => ∃ W, DecInv 0 s₀ (64 * k) W s) ((s₀.x 2).toNat + 1) ?_ ?_ 0 s₁
      ⟨[], by simpa using h₁⟩).mono ?_
    · rintro k s ⟨W, hI⟩ ht
      rw [test_geu (by omega) (by omega) hI.x2] at ht; simp at ht; have := hI.le; omega
    · rintro k s ⟨W, hI⟩ ht
      rw [test_geu (by omega) (by omega) hI.x2] at ht; simp at ht
      apply Isa.block_rule
      have := neon_advance hp hI (by have := hI.le; omega)
      rw [show 64 * k + 64 = 64 * (k + 1) by omega] at this
      exact ⟨_, this⟩
    · rintro s ⟨k, ⟨W, hk⟩, _⟩; exact ⟨_, _, hk⟩
  rintro s ⟨j, W, hI⟩
  apply Isa.seq_rule (fun s => ∃ j W, DecInv 0 s₀ j W s ∧ (s₀.x 2).toNat - j < 4)
  · refine (Isa.while_rule (fun k s => ∃ W, DecInv 0 s₀ (j + 4 * k) W s) ((s₀.x 2).toNat + 1) ?_ ?_ 0 s
      ⟨W, by simpa using hI⟩).mono ?_
    · rintro k s ⟨W, hI⟩ ht
      rw [test_geu (by omega) (by omega) hI.x2] at ht; simp at ht; have := hI.le; omega
    · rintro k s ⟨W, hI⟩ ht
      rw [test_geu (by omega) (by omega) hI.x2] at ht; simp at ht
      apply Isa.block_rule
      have := scalar_advance hp hI (by have := hI.le; omega) (scalar_dstep s)
      rw [show j + 4 * k + 4 = j + 4 * (k + 1) by omega] at this
      exact ⟨_, this⟩
    · rintro s ⟨k, ⟨W, hk⟩, ht⟩
      refine ⟨_, _, hk, ?_⟩
      rw [test_geu (by omega) (by have := hk.le; omega) hk.x2] at ht; simp at ht; exact ht
  rintro s ⟨j, W, hI, hlt⟩
  have hle := hI.le
  have finish := fun {t out ok s'} (hj : j + t.length = (s₀.x 2).toNat) =>
    raw_finish (t := t) (out := out) (ok := ok) (s' := s') hp hI hj
  apply Isa.ite_rule <;> intro h3 <;> rw [test_eqi (by omega) (by omega) hI.x2] at h3 <;> simp at h3
  · apply Isa.block_rule
    exact finish (t := [chr s 0, chr s 1, chr s 2]) (by simp; omega) (by simp) (read3 s)
      (decodeRaw_three_eq _ _ _) (by simp [three]) (three_step s)
  apply Isa.ite_rule <;> intro h2 <;> rw [test_eqi (by omega) (by omega) hI.x2] at h2 <;> simp at h2
  · apply Isa.block_rule
    exact finish (t := [chr s 0, chr s 1]) (by simp; omega) (by simp) (read2 s)
      (decodeRaw_two_eq _ _) (by simp [two]) (two_step s)
  apply Isa.ite_rule <;> intro h1 <;> rw [test_eqi (by omega) (by omega) hI.x2] at h1 <;> simp at h1
  · apply Isa.block_rule
    exact finish (t := [chr s 0]) (by simp; omega) (by simp) (read1 s) rfl rfl (one_step s)
  · apply Isa.block_rule
    exact finish (t := []) (by simp; omega) (by simp) (by simp [Mem.read]) rfl rfl (zero_step s)

end VB64.Arm
