import VB64.X86.DecodeProof

/-! # x86-64 decode: the final quad, related to the AArch64 proof's `lastBytes` and `lastErr` -/

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace VB64.X86
open Instr

variable [A : Alphabet]

def npOf (c : Byte) : BitVec 64 := if c = padChar then 0 else 1

def padBlk (k : Nat) : List Instr := [ldb rcx rsi k] ++ isNotPad

theorem notPad_bits (c : Byte) :
    (((BitVec.ofNat 64 61 - c.zeroExtend 64) ||| (c.zeroExtend 64 - BitVec.ofNat 64 61)) >>> 63) =
      if c = 61 then 0 else 1 := by
  by_cases h : c = 61
  · subst h; decide
  · rw [if_neg h]; bv_decide

theorem padBlk_r11 (t : State) (k : Nat) : (isa.runBlock (padBlk k) t).r r11 = npOf (dchr t k) := by
  simp only [padBlk, isNotPad]; rsimp
  simp (config := {decide := true}) only [rcx, r10, r11, rsi, if_true, if_false]
  rw [npOf, padChar_eq, ← notPad_bits]
  rfl

theorem padBlk_r (t : State) (k : Nat) (r : Reg) (hr : r ∉ [rcx, r10, r11]) :
    (isa.runBlock (padBlk k) t).r r = t.r r := r_block _ (by simp [padBlk, isNotPad, rIn, writesR, rcx, r10, r11]) t r hr
theorem padBlk_mem (t : State) (k : Nat) : (isa.runBlock (padBlk k) t).mem = t.mem :=
  mem_block (by simp [padBlk, isNotPad, noStore]) t
theorem padBlk_x (t : State) (k : Nat) : (isa.runBlock (padBlk k) t).x = t.x :=
  x_block_all (by simp [padBlk, isNotPad, xIn, writesX]) t

def padHead : List Instr :=
  padBlk 3 ++ [movi r9 1, sub r9 r11] ++ padBlk 2 ++ [movi r10 1, sub r10 r11, and r10 r9, add r9 r10] ++ [xor rax rax]

theorem padHead_r9 (t : State) : (isa.runBlock padHead t).r r9 =
    (1 - npOf (dchr t 3)) + ((1 - npOf (dchr t 2)) &&& (1 - npOf (dchr t 3))) := by
  simp only [padHead]
  repeat rw [Isa.runBlock_append]
  have a1 := padBlk_r11 t 3
  have m1 := padBlk_mem t 3
  have r1 := padBlk_r t 3
  generalize isa.runBlock (padBlk 3) t = t1 at a1 m1 r1
  have b9 : (isa.runBlock [movi r9 1, sub r9 r11] t1).r r9 = 1 - t1.r r11 := by rsimp <;> simp [r9, r11]
  have bm : (isa.runBlock [movi r9 1, sub r9 r11] t1).mem = t1.mem := by rsimp
  have bs : (isa.runBlock [movi r9 1, sub r9 r11] t1).r rsi = t1.r rsi := by rsimp <;> simp [r9, rsi]
  generalize isa.runBlock [movi r9 1, sub r9 r11] t1 = t2 at b9 bm bs
  have c11 := padBlk_r11 t2 2
  have c9 : (isa.runBlock (padBlk 2) t2).r r9 = t2.r r9 := padBlk_r t2 2 r9 (by decide)
  generalize isa.runBlock (padBlk 2) t2 = t3 at c11 c9
  have d9 : (isa.runBlock [movi r10 1, sub r10 r11, and r10 r9, add r9 r10] t3).r r9 =
      t3.r r9 + ((1 - t3.r r11) &&& t3.r r9) := by rsimp <;> simp [r9, r10, r11]
  generalize isa.runBlock [movi r10 1, sub r10 r11, and r10 r9, add r9 r10] t3 = t4 at d9
  have e9 : (isa.runBlock [xor rax rax] t4).r r9 = t4.r r9 := by rsimp <;> simp [r9, rax]
  rw [e9, d9, c11, c9, b9, a1]
  simp only [dchr, bm, bs, m1, r1 rsi (by decide)]

theorem padHead_rax (t : State) : (isa.runBlock padHead t).r rax = 0 := by
  simp only [padHead]; rw [Isa.runBlock_append]; rsimp <;> simp [rax]
theorem padHead_r (t : State) (r : Reg) (hr : r ∉ [rax, rcx, r9, r10, r11]) :
    (isa.runBlock padHead t).r r = t.r r := r_block _ (by decide) t r hr
theorem padHead_mem (t : State) : (isa.runBlock padHead t).mem = t.mem := mem_block (by decide) t
theorem padHead_x (t : State) : (isa.runBlock padHead t).x = t.x := x_block_all (by decide) t

theorem r9_spec (c2 c3 : Byte) :
    (1 - npOf c3) + ((1 - npOf c2) &&& (1 - npOf c3)) = 0 - VB64.lastP3 c3 - VB64.lastP2 c2 c3 := by
  simp only [npOf, VB64.lastP3, VB64.lastP2, VB64.padMask]
  by_cases h3 : c3 = padChar <;> by_cases h2 : c2 = padChar <;> simp [h3, h2] <;> decide

def pm (r : BitVec 64) (k : Nat) : BitVec 64 := (BitVec.ofNat 64 (k - 1) - r).sshiftRight 63

theorem chk_x6 (t : State) (k bits : Nat) : (isa.runBlock (checkZeroIfPad k bits) t).x 6 =
    lane (· ||| ·) (t.x 6) (movqV ((t.r rax &&& BitVec.ofNat 64 (2 ^ bits - 1)) &&& pm (t.r r9) k)) := by
  simp only [checkZeroIfPad, padMask]; rsimp <;> simp [rax, r9, r10, r11, pm] <;> rfl
theorem chk_r (t : State) (k bits : Nat) (r : Reg) (hr : r ∉ [r10, r11]) :
    (isa.runBlock (checkZeroIfPad k bits) t).r r = t.r r :=
  r_block _ (by simp [checkZeroIfPad, padMask, rIn, writesR, r10, r11]) t r hr
theorem chk_mem (t : State) (k bits : Nat) : (isa.runBlock (checkZeroIfPad k bits) t).mem = t.mem :=
  mem_block (by simp [checkZeroIfPad, padMask, noStore]) t
theorem chk_x (t : State) (k bits : Nat) (j : X) (hj : j ∉ [5, 6]) :
    (isa.runBlock (checkZeroIfPad k bits) t).x j = t.x j :=
  x_block _ (by simp [checkZeroIfPad, padMask, xIn, writesX]) t j hj

theorem clr_rax (t : State) (k : Nat) : (isa.runBlock (clearIfPad k) t).r rax =
    t.r rax &&& ~~~(BitVec.ofNat 64 (flagBit + 63) &&& pm (t.r r9) k) := by
  simp only [clearIfPad, padMask]; rsimp <;> simp [rax, r9, r10, r11, pm] <;> rfl
theorem clr_r (t : State) (k : Nat) (r : Reg) (hr : r ∉ [rax, r10, r11]) :
    (isa.runBlock (clearIfPad k) t).r r = t.r r :=
  r_block _ (by simp [clearIfPad, padMask, rIn, writesR, rax, r10, r11]) t r hr
theorem clr_mem (t : State) (k : Nat) : (isa.runBlock (clearIfPad k) t).mem = t.mem :=
  mem_block (by simp [clearIfPad, padMask, noStore]) t
theorem clr_x (t : State) (k : Nat) : (isa.runBlock (clearIfPad k) t).x = t.x :=
  x_block_all (by simp [clearIfPad, padMask, xIn, writesX]) t

def lA1 (w0 w1 : BitVec 64) : BitVec 64 := dstep (dstep 0 w0) w1
def lA2 (w0 w1 w2 R : BitVec 64) : BitVec 64 :=
  dstep (lA1 w0 w1) w2 &&& ~~~(BitVec.ofNat 64 (flagBit + 63) &&& pm R 2)
def lA3 (w0 w1 w2 w3 R : BitVec 64) : BitVec 64 :=
  dstep (lA2 w0 w1 w2 R) w3 &&& ~~~(BitVec.ofNat 64 (flagBit + 63) &&& pm R 1)
def lC2 (w0 w1 R : BitVec 64) : BitVec 64 := (lA1 w0 w1 &&& BitVec.ofNat 64 (2 ^ 4 - 1)) &&& pm R 2
def lC1 (w0 w1 w2 R : BitVec 64) : BitVec 64 := (lA2 w0 w1 w2 R &&& BitVec.ofNat 64 (2 ^ 2 - 1)) &&& pm R 1

def lR (s : State) : BitVec 64 := (1 - npOf (dchr s 3)) + ((1 - npOf (dchr s 2)) &&& (1 - npOf (dchr s 3)))

def addDi : List Instr := [addi rdi 3]
theorem addDi_mem (t : State) : (isa.runBlock addDi t).mem = t.mem := mem_block (by decide) t
theorem addDi_x (t : State) : (isa.runBlock addDi t).x = t.x := x_block_all (by decide) t
theorem addDi_r (t : State) (r : Reg) (hr : r ∉ [rdi]) : (isa.runBlock addDi t).r r = t.r r :=
  r_block _ (by decide) t r hr
theorem addDi_rdi (t : State) : (isa.runBlock addDi t).r rdi = t.r rdi + BitVec.ofNat 64 3 := by
  simp only [addDi]; rsimp <;> simp [rdi]

theorem decLast_split : decLast = padHead ++ decChar 0 ++ decChar 1 ++ checkZeroIfPad 2 4 ++ decChar 2 ++
    clearIfPad 2 ++ checkZeroIfPad 1 2 ++ decChar 3 ++ clearIfPad 1 ++ decStore ++ addDi := by
  simp only [decLast, padHead, padBlk, addDi, List.append_assoc]

structure LastSym (s s' : State) : Prop where
  mem : s'.mem = s.mem.write (s.r rdi)
    [(lA3 (cw (dchr s 0)) (cw (dchr s 1)) (cw (dchr s 2)) (cw (dchr s 3)) (lR s) >>> 16).extractLsb' 0 8,
     (lA3 (cw (dchr s 0)) (cw (dchr s 1)) (cw (dchr s 2)) (cw (dchr s 3)) (lR s) >>> 8).extractLsb' 0 8,
     (lA3 (cw (dchr s 0)) (cw (dchr s 1)) (cw (dchr s 2)) (cw (dchr s 3)) (lR s)).extractLsb' 0 8]
  x6 : s'.x 6 = lane (· ||| ·) (lane (· ||| ·) (lane (· ||| ·) (s.x 6)
    (movqV (lC2 (cw (dchr s 0)) (cw (dchr s 1)) (lR s))))
    (movqV (lC1 (cw (dchr s 0)) (cw (dchr s 1)) (cw (dchr s 2)) (lR s))))
    (movqV (lA3 (cw (dchr s 0)) (cw (dchr s 1)) (cw (dchr s 2)) (cw (dchr s 3)) (lR s) >>> 24))
  di : s'.r rdi = s.r rdi + BitVec.ofNat 64 3
  d9 : s'.r r9 = lR s
  d8 : s'.r r8 = s.r r8

theorem last_sym (s : State) : LastSym s (isa.runBlock decLast s) := by
  rw [decLast_split]
  repeat rw [Isa.runBlock_append]
  -- padHead
  have h9 := padHead_r9 s
  have ha := padHead_rax s
  have hm := padHead_mem s
  have hr := padHead_r s
  have hx := padHead_x s
  generalize isa.runBlock padHead s = t0 at h9 ha hm hr hx
  have hd : dchr t0 = dchr s := by funext k; simp only [dchr, hm, hr rsi (by decide)]
  have pdc : ∀ (t : State) k, dchr (isa.runBlock (decChar k) t) = dchr t := fun t k => by
    funext j; simp only [dchr, decChar_mem, decChar_r t k rsi (by decide)]
  have pdk : ∀ (t : State) k b, dchr (isa.runBlock (checkZeroIfPad k b) t) = dchr t := fun t k b => by
    funext j; simp only [dchr, chk_mem, chk_r t k b rsi (by decide)]
  have pdl : ∀ (t : State) k, dchr (isa.runBlock (clearIfPad k) t) = dchr t := fun t k => by
    funext j; simp only [dchr, clr_mem, clr_r t k rsi (by decide)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
  simp (config := {decide := true}) only [addDi_mem, addDi_x, addDi_rdi, addDi_r, decStore_mem, decStore_x6,
      decStore_r, clr_rax, clr_r, clr_mem, clr_x, decChar_rax', decChar_r, decChar_mem, decChar_x,
      chk_r, chk_mem, chk_x6, chk_x, pdc, pdk, pdl, hd, ha, h9, hm, hr, hx, lA3, lA2, lA1, lC2, lC1, lR]

def bm (b : Bool) : BitVec 64 := if b then BitVec.allOnes 64 else 0
def b1 (b : Bool) : BitVec 64 := if b then 1 else 0

set_option maxHeartbeats 4000000 in
theorem last_bytes_bits (b0 b1' b2 b3 p2 p3 : Bool) (q0 q1 q2 q3 : BitVec 6)
    (h3 : p3 = true → b3 = false) (h2 : p2 = true → b2 = false) :
    let A := lA3 (cwOf b0 q0) (cwOf b1' q1) (cwOf b2 q2) (cwOf b3 q3) (b1 p3 + (b1 p2 &&& b1 p3))
    let G := (((((0 : BitVec 64) <<< 6 ||| (qOf b0 q0).setWidth 64) <<< 6 ||| (qOf b1' q1).setWidth 64) <<< 6 |||
      ((qOf b2 q2).setWidth 64 &&& ~~~(bm p3 &&& bm p2))) <<< 6) ||| ((qOf b3 q3).setWidth 64 &&& ~~~(bm p3))
    [(A >>> 16).extractLsb' 0 8, (A >>> 8).extractLsb' 0 8, A.extractLsb' 0 8] =
      [(G >>> 16).extractLsb' 0 8, (G >>> 8).extractLsb' 0 8, G.extractLsb' 0 8] := by
  simp only [lA3, lA2, lA1, dstep, cwOf, qOf, bm, b1, pm, flagBit, List.cons.injEq, and_true]
  cases p3 <;> cases p2 <;> cases b0 <;> cases b1' <;> cases b2 <;> cases b3 <;>
    simp at h3 h2 <;> simp only [if_true, if_false, Bool.false_eq_true] <;> refine ⟨?_, ?_, ?_⟩ <;> bv_decide

set_option maxHeartbeats 4000000 in
theorem last_err_bits (b0 b1' b2 b3 p2 p3 : Bool) (q0 q1 q2 q3 : BitVec 6)
    (h3 : p3 = true → b3 = false) (h2 : p2 = true → b2 = false) :
    let R := b1 p3 + (b1 p2 &&& b1 p3)
    let A := lA3 (cwOf b0 q0) (cwOf b1' q1) (cwOf b2 q2) (cwOf b3 q3) R
    let P2 := bm p3 &&& bm p2
    (lC2 (cwOf b0 q0) (cwOf b1' q1) R = 0 ∧ lC1 (cwOf b0 q0) (cwOf b1' q1) (cwOf b2 q2) R = 0 ∧ A >>> 24 = 0) ↔
      (bm (!b0) ||| bm (!b1') ||| (bm (!b2) &&& ~~~P2) ||| (bm (!b3) &&& ~~~(bm p3)) |||
        ((qOf b1' q1).setWidth 64 &&& 15 &&& P2) ||| (((qOf b2 q2).setWidth 64 &&& ~~~P2) &&& 3 &&& bm p3)) = 0 := by
  simp only [lA3, lA2, lA1, lC2, lC1, dstep, cwOf, qOf, bm, b1, pm, flagBit]
  cases p3 <;> cases p2 <;> cases b0 <;> cases b1' <;> cases b2 <;> cases b3 <;>
    simp at h3 h2 <;> simp only [if_true, if_false, Bool.false_eq_true, Bool.not_true, Bool.not_false] <;>
    bv_decide

theorem one_sub_npOf (c : Byte) : 1 - npOf c = b1 (decide (c = padChar)) := by
  by_cases h : c = padChar <;> simp [npOf, b1, h]
theorem padMask_bm (c : Byte) : VB64.padMask c = bm (decide (c = padChar)) := by
  by_cases h : c = padChar <;> simp [VB64.padMask, bm, h]
theorem clsErr_bm (c : Byte) : VB64.clsErr c = bm (!qok c) := by
  cases h : qok c <;> simp [VB64.clsErr, bm, h]
theorem pad_ok (c : Byte) : decide (c = padChar) = true → qok c = false := by
  intro h; simp at h; subst h; exact VB64.qok_pad

theorem cwOf_qOf (b : Bool) (q : BitVec 6) : cwOf b (qOf b q) = cwOf b q := by
  cases b <;> simp [cwOf, qOf]

theorem lR_eq (s : State) : lR s = b1 (decide (dchr s 3 = padChar)) +
    (b1 (decide (dchr s 2 = padChar)) &&& b1 (decide (dchr s 3 = padChar))) := by
  simp only [lR, one_sub_npOf]

theorem last_bytes (c0 c1 c2 c3 : Byte) :
    let A := lA3 (cw c0) (cw c1) (cw c2) (cw c3)
      (b1 (decide (c3 = padChar)) + (b1 (decide (c2 = padChar)) &&& b1 (decide (c3 = padChar))))
    [(A >>> 16).extractLsb' 0 8, (A >>> 8).extractLsb' 0 8, A.extractLsb' 0 8] = VB64.lastBytes c0 c1 c2 c3 := by
  simp only [cw_eq, VB64.lastBytes, VB64.lastGroup, VB64.lastM2, VB64.lastM3, VB64.lastP2, VB64.lastP3, padMask_bm,
    leBytes_one, List.cons_append, List.nil_append]
  rw [← qOf_eq c0, ← qOf_eq c1, ← qOf_eq c2, ← qOf_eq c3]
  simp only [cwOf_qOf]
  exact last_bytes_bits _ _ _ _ _ _ _ _ _ _ (pad_ok c3) (pad_ok c2)

theorem last_err (c0 c1 c2 c3 : Byte) :
    let R := b1 (decide (c3 = padChar)) + (b1 (decide (c2 = padChar)) &&& b1 (decide (c3 = padChar)))
    (lC2 (cw c0) (cw c1) R = 0 ∧ lC1 (cw c0) (cw c1) (cw c2) R = 0 ∧ lA3 (cw c0) (cw c1) (cw c2) (cw c3) R >>> 24 = 0) ↔
      VB64.lastErr c0 c1 c2 c3 = 0 := by
  simp only [cw_eq, VB64.lastErr, VB64.lastM2, VB64.lastP2, VB64.lastP3, padMask_bm, clsErr_bm]
  rw [← qOf_eq c1, ← qOf_eq c2]
  simp only [cwOf_qOf]
  exact last_err_bits _ _ _ _ _ _ _ _ _ _ (pad_ok c3) (pad_ok c2)

theorem or3_iff (E a b c : Prop) : (((E ∨ ¬a) ∨ ¬b) ∨ ¬c) ↔ E ∨ ¬(a ∧ b ∧ c) := by
  rcases Classical.em a with ha | ha <;> rcases Classical.em b with hb | hb <;>
    rcases Classical.em c with hc | hc <;> simp [ha, hb, hc]

structure DLastStep (s s' : State) : Prop where
  mem : s'.mem = s.mem.write (s.r rdi) (VB64.lastBytes (dchr s 0) (dchr s 1) (dchr s 2) (dchr s 3))
  err : errOf s' ↔ errOf s ∨ VB64.lastErr (dchr s 0) (dchr s 1) (dchr s 2) (dchr s 3) ≠ 0
  di : s'.r rdi = s.r rdi + BitVec.ofNat 64 3
  d9 : s'.r r9 = 0 - VB64.lastP3 (dchr s 3) - VB64.lastP2 (dchr s 2) (dchr s 3)
  d8 : s'.r r8 = s.r r8

theorem dlast_step (s : State) : DLastStep s (isa.runBlock decLast s) := by
  have hL := last_sym s
  refine ⟨?_, ?_, hL.di, by rw [hL.d9, lR, r9_spec], hL.d8⟩
  · rw [hL.mem, lR_eq, last_bytes]
  · have key := last_err (dchr s 0) (dchr s 1) (dchr s 2) (dchr s 3)
    simp only at key
    unfold errOf
    rw [hL.x6, por_ne, por_ne, por_ne, movq_ne, movq_ne, movq_ne, lR_eq]
    simp only [ne_eq, ← key]
    exact or3_iff _ _ _ _

end VB64.X86
