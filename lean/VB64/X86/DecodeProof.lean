import VB64.X86.EncodeMain
import VB64.DecodeShared
import VB64.X86.Vec

/-! # x86-64 decode: the scalar character classifier and the 4-char scalar block -/

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace VB64.X86
open Instr

variable [A : Alphabet]

def rng (w : BitVec 64) (lo hi base : Nat) : BitVec 64 :=
  let m := ~~~(((BitVec.ofNat 64 hi - w) ||| (w - BitVec.ofNat 64 lo)).sshiftRight 63)
  ((w - BitVec.ofNat 64 lo + BitVec.ofNat 64 base) &&& m) ||| ((m >>> 63) <<< 40)

def clsW (w : BitVec 64) : BitVec 64 :=
  rng w 65 90 0 ||| rng w 97 122 26 ||| rng w 48 57 52 |||
    rng w char62 char62 62 ||| rng w char63 char63 63

theorem clsW_eq : ∀ c : Byte, clsW (c.zeroExtend 64) =
    if qok c then (qval c).setWidth 64 ||| BitVec.ofNat 64 flagBit else 0 := by decide_alphabet

def rngBlk (lo hi base : Nat) : List Instr :=
  [mov r10 rcx, subi r10 lo, movi r11 (BitVec.ofNat 64 hi), sub r11 rcx, or r11 r10, sari r11 63,
   Instr.not r11, addi r10 base, and r10 r11, or rax r10, shri r11 63, shli r11 40, or rax r11]

theorem rngBlk_rax (lo hi base : Nat) (s : State) :
    (isa.runBlock (rngBlk lo hi base) s).r rax = s.r rax ||| rng (s.r rcx) lo hi base := by
  simp only [rngBlk]
  rsimp
  simp only [rax, rcx, r10, r11, Nat.reduceEqDiff, if_true, if_false, rng]
  bv_decide

theorem rngBlk_r (lo hi base : Nat) (s : State) (r : Reg) (hr : r ∉ [rax, r10, r11]) :
    (isa.runBlock (rngBlk lo hi base) s).r r = s.r r :=
  r_block _ (by simp [rngBlk, rIn, writesR, rax, r10, r11]) s r hr

theorem decChar_split (k : Nat) : decChar k = [shli rax 6, ldb rcx rsi k] ++ rngBlk 65 90 0 ++
    rngBlk 97 122 26 ++ rngBlk 48 57 52 ++ rngBlk char62 char62 62 ++ rngBlk char63 char63 63 ++
    [movi r10 (BitVec.ofNat 64 flagBit), xor rax r10] := rfl

theorem decChar_rax (s : State) (k : Nat) : (isa.runBlock (decChar k) s).r rax =
    ((s.r rax <<< 6) ||| clsW ((s.mem (s.r rsi + BitVec.ofNat 64 k)).zeroExtend 64)) ^^^ BitVec.ofNat 64 flagBit := by
  rw [decChar_split]
  repeat rw [Isa.runBlock_append]
  generalize h0 : isa.runBlock [shli rax 6, ldb rcx rsi k] s = s0
  have a0 : s0.r rax = s.r rax <<< 6 := by subst h0; rsimp <;> simp [rax, rcx]
  have c0 : s0.r rcx = (s.mem (s.r rsi + BitVec.ofNat 64 k)).zeroExtend 64 := by
    subst h0; rsimp <;> simp [rax, rcx, rsi]
  generalize h1 : isa.runBlock (rngBlk 65 90 0) s0 = s1
  have a1 := h1 ▸ rngBlk_rax 65 90 0 s0
  have c1 : s1.r rcx = s0.r rcx := h1 ▸ rngBlk_r _ _ _ s0 rcx (by decide)
  generalize h2 : isa.runBlock (rngBlk 97 122 26) s1 = s2
  have a2 := h2 ▸ rngBlk_rax 97 122 26 s1
  have c2 : s2.r rcx = s1.r rcx := h2 ▸ rngBlk_r _ _ _ s1 rcx (by decide)
  generalize h3 : isa.runBlock (rngBlk 48 57 52) s2 = s3
  have a3 := h3 ▸ rngBlk_rax 48 57 52 s2
  have c3 : s3.r rcx = s2.r rcx := h3 ▸ rngBlk_r _ _ _ s2 rcx (by decide)
  generalize h4 : isa.runBlock (rngBlk char62 char62 62) s3 = s4
  have a4 := h4 ▸ rngBlk_rax char62 char62 62 s3
  have c4 : s4.r rcx = s3.r rcx := h4 ▸ rngBlk_r _ _ _ s3 rcx (by decide)
  generalize h5 : isa.runBlock (rngBlk char63 char63 63) s4 = s5
  have a5 := h5 ▸ rngBlk_rax char63 char63 63 s4
  have e : (isa.runBlock [movi r10 (BitVec.ofNat 64 flagBit), xor rax r10] s5).r rax =
      s5.r rax ^^^ BitVec.ofNat 64 flagBit := by rsimp <;> simp [rax, r10]
  rw [e, a5, a4, a3, a2, a1, a0, c4, c3, c2, c1, c0, clsW]
  simp only [BitVec.or_assoc]

theorem decChar_r (s : State) (k : Nat) (r : Reg) (hr : r ∉ [rax, rcx, r10, r11]) :
    (isa.runBlock (decChar k) s).r r = s.r r :=
  r_block _ (by simp [decChar_split, rngBlk, rIn, writesR, rax, rcx, r10, r11]) s r hr
theorem decChar_x (s : State) (k : Nat) : (isa.runBlock (decChar k) s).x = s.x :=
  x_block_all (by simp [decChar_split, rngBlk, xIn, writesX]) s
theorem decChar_mem (s : State) (k : Nat) : (isa.runBlock (decChar k) s).mem = s.mem :=
  mem_block (by simp [decChar_split, rngBlk, noStore]) s

def dstep (a w : BitVec 64) : BitVec 64 := ((a <<< 6) ||| w) ^^^ BitVec.ofNat 64 flagBit
def cwOf (ok : Bool) (q : BitVec 6) : BitVec 64 := if ok then q.setWidth 64 ||| BitVec.ofNat 64 flagBit else 0
def qOf (ok : Bool) (q : BitVec 6) : BitVec 6 := if ok then q else 0

theorem grp_bytes (b0 b1 b2 b3 : Bool) (q0 q1 q2 q3 : BitVec 6) :
    let g := dstep (dstep (dstep (dstep 0 (cwOf b0 q0)) (cwOf b1 q1)) (cwOf b2 q2)) (cwOf b3 q3)
    [(g >>> 16).extractLsb' 0 8, (g >>> 8).extractLsb' 0 8, g.extractLsb' 0 8] =
      bytesOf (qOf b0 q0 ++ qOf b1 q1 ++ qOf b2 q2 ++ qOf b3 q3) := by
  have := VB64.pack_quad (qOf b0 q0) (qOf b1 q1) (qOf b2 q2) (qOf b3 q3)
  simp only at this ⊢
  rw [← this]
  simp only [leBytes, List.ofFn_succ, List.ofFn_zero, List.cons_append, List.nil_append, List.cons.injEq, and_true]
  simp only [dstep, cwOf, qOf, flagBit]
  refine ⟨?_, ?_, ?_⟩ <;> cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp only [if_true, if_false, Bool.false_eq_true] <;> bv_decide

theorem grp_err (b0 b1 b2 b3 : Bool) (q0 q1 q2 q3 : BitVec 6) :
    (dstep (dstep (dstep (dstep 0 (cwOf b0 q0)) (cwOf b1 q1)) (cwOf b2 q2)) (cwOf b3 q3) >>> 24 = 0) ↔
      (b0 && b1 && b2 && b3) = true := by
  simp only [dstep, cwOf, flagBit]
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp only [if_true, if_false, Bool.false_eq_true,
    Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, iff_true, iff_false] <;> bv_decide

def movqV (v : BitVec 64) : V := fun i => if i.val < 8 then v.extractLsb' (8 * i.val) 8 else 0

theorem bv_zero_bytes (v : BitVec 64) : v = 0 ↔ (v.extractLsb' 0 8 = 0 ∧ v.extractLsb' 8 8 = 0 ∧
    v.extractLsb' 16 8 = 0 ∧ v.extractLsb' 24 8 = 0 ∧ v.extractLsb' 32 8 = 0 ∧ v.extractLsb' 40 8 = 0 ∧
    v.extractLsb' 48 8 = 0 ∧ v.extractLsb' 56 8 = 0) := by
  constructor
  · intro h; subst h; decide
  · intro h; bv_decide

theorem movq_ne (v : BitVec 64) : (∃ i, movqV v i ≠ 0) ↔ v ≠ 0 := by
  rw [ne_eq, bv_zero_bytes]
  constructor
  · rintro ⟨i, hi⟩ h
    obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
    apply hi; simp only [movqV]
    match i with
    | ⟨0, _⟩ => simpa using h0 | ⟨1, _⟩ => simpa using h1 | ⟨2, _⟩ => simpa using h2
    | ⟨3, _⟩ => simpa using h3 | ⟨4, _⟩ => simpa using h4 | ⟨5, _⟩ => simpa using h5
    | ⟨6, _⟩ => simpa using h6 | ⟨7, _⟩ => simpa using h7
    | ⟨n + 8, _⟩ => simp; omega
  · intro h
    refine Classical.byContradiction fun hc => ?_
    simp only [not_exists, ne_eq, Classical.not_not] at hc
    exact h ⟨by simpa [movqV, fin16_val] using hc 0, by simpa [movqV, fin16_val] using hc 1, by simpa [movqV, fin16_val] using hc 2,
      by simpa [movqV, fin16_val] using hc 3, by simpa [movqV, fin16_val] using hc 4, by simpa [movqV, fin16_val] using hc 5,
      by simpa [movqV, fin16_val] using hc 6, by simpa [movqV, fin16_val] using hc 7⟩

theorem por_ne (a b : V) : (∃ i, lane (· ||| ·) a b i ≠ 0) ↔ (∃ i, a i ≠ 0) ∨ (∃ i, b i ≠ 0) := by
  simp only [lane, ne_eq]
  constructor
  · rintro ⟨i, hi⟩
    by_cases ha : a i = 0
    · exact Or.inr ⟨i, fun hb => hi (by rw [ha, hb]; rfl)⟩
    · exact Or.inl ⟨i, ha⟩
  · rintro (⟨i, hi⟩ | ⟨i, hi⟩) <;> refine ⟨i, fun h => hi ?_⟩ <;> bv_decide

theorem decStore_mem (t : State) : (isa.runBlock decStore t).mem = t.mem.write (t.r rdi)
    [(t.r rax >>> 16).extractLsb' 0 8, (t.r rax >>> 8).extractLsb' 0 8, (t.r rax).extractLsb' 0 8] := by
  simp only [decStore]; rsimp; simp only [rdi, rax, r10, leBytes_one, add_ofNat_zero]; simp; rw [write3]
theorem decStore_x6 (t : State) : (isa.runBlock decStore t).x 6 = lane (· ||| ·) (t.x 6) (movqV (t.r rax >>> 24)) := by
  simp only [decStore]; rsimp <;> simp [rax, r10] <;> rfl
theorem decStore_x (t : State) (k : X) (hk : k ∉ [5, 6]) : (isa.runBlock decStore t).x k = t.x k :=
  x_block _ (by decide) t k hk
theorem decStore_r (t : State) (r : Reg) (hr : r ∉ [rax, r10]) : (isa.runBlock decStore t).r r = t.r r :=
  r_block _ (by decide) t r hr

abbrev dchr (s : State) (k : Nat) : Byte := s.mem (s.r rsi + BitVec.ofNat 64 k)
def cw (c : Byte) : BitVec 64 := clsW (c.zeroExtend 64)
def errOf (s : State) : Prop := ∃ i, s.x 6 i ≠ 0

theorem qval_bad {c : Byte} (h : qok c = false) : qval c = 0 := by
  simp only [qok, qval] at *; cases e : dec6 c <;> simp_all
theorem cw_eq (c : Byte) : cw c = cwOf (qok c) (qval c) := by
  rw [cw, clsW_eq]; cases h : qok c
  · simp [cwOf, h]
  · simp [cwOf, h]
theorem qOf_eq (c : Byte) : qOf (qok c) (qval c) = qval c := by
  cases h : qok c
  · simp [qOf, qval_bad h]
  · simp [qOf]

theorem decChar_rax' (s : State) (k : Nat) : (isa.runBlock (decChar k) s).r rax = dstep (s.r rax) (cw (dchr s k)) :=
  decChar_rax s k

def decQuad : List Instr := [xor rax rax] ++ decChar 0 ++ decChar 1 ++ decChar 2 ++ decChar 3

set_option maxRecDepth 100000 in
theorem decQuad_r (s : State) (r : Reg) (hr : r ∉ [rax, rcx, r10, r11]) :
    (isa.runBlock decQuad s).r r = s.r r :=
  r_block _ (by decide_alphabet) s r hr
set_option maxRecDepth 100000 in
theorem decQuad_x (s : State) : (isa.runBlock decQuad s).x = s.x :=
  x_block_all (by decide_alphabet) s
set_option maxRecDepth 100000 in
theorem decQuad_mem (s : State) : (isa.runBlock decQuad s).mem = s.mem :=
  mem_block (by decide_alphabet) s

set_option maxRecDepth 100000 in
theorem decQuad_rax (s : State) : (isa.runBlock decQuad s).r rax =
    dstep (dstep (dstep (dstep 0 (cw (dchr s 0))) (cw (dchr s 1))) (cw (dchr s 2))) (cw (dchr s 3)) := by
  simp only [decQuad]
  repeat rw [Isa.runBlock_append]
  have a0 : (isa.runBlock [xor rax rax] s).r rax = 0 := by rsimp <;> simp [rax]
  have m0 : (isa.runBlock [xor rax rax] s).mem = s.mem := by rsimp
  have r0 : (isa.runBlock [xor rax rax] s).r rsi = s.r rsi := by rsimp <;> simp [rax, rsi]
  generalize isa.runBlock [xor rax rax] s = s0 at a0 m0 r0
  have k : ∀ (t : State) k, dchr (isa.runBlock (decChar k) t) = dchr t := fun t k => by
    funext j; simp only [dchr, decChar_mem, decChar_r t k rsi (by decide)]
  rw [decChar_rax', k, decChar_rax', k, decChar_rax', k, decChar_rax', a0]
  simp only [dchr, m0, r0]

structure DStep (s s' : State) : Prop where
  mem : s'.mem = s.mem.write (s.r rdi) (quadBytes (dchr s 0) (dchr s 1) (dchr s 2) (dchr s 3))
  err : errOf s' ↔ errOf s ∨ (qok (dchr s 0) && qok (dchr s 1) && qok (dchr s 2) && qok (dchr s 3)) = false
  si : s'.r rsi = s.r rsi + BitVec.ofNat 64 4
  di : s'.r rdi = s.r rdi + BitVec.ofNat 64 3
  dx : s'.r rdx = s.r rdx - BitVec.ofNat 64 4
  d8 : s'.r r8 = s.r r8
  d9 : s'.r r9 = s.r r9
  xk : ∀ k : X, 7 ≤ k.val → s'.x k = s.x k



def dAdv : List Instr := [addi rsi 4, addi rdi 3, subi rdx 4]
theorem dAdv_mem (t : State) : (isa.runBlock dAdv t).mem = t.mem := mem_block (by decide) t
theorem dAdv_x (t : State) : (isa.runBlock dAdv t).x = t.x := x_block_all (by decide) t
theorem dAdv_r (t : State) (r : Reg) (hr : r ∉ [rsi, rdi, rdx]) : (isa.runBlock dAdv t).r r = t.r r :=
  r_block _ (by decide) t r hr
theorem dAdv_rsi (t : State) : (isa.runBlock dAdv t).r rsi = t.r rsi + BitVec.ofNat 64 4 := by
  simp only [dAdv]; rsimp <;> simp [rsi, rdi, rdx]
theorem dAdv_rdi (t : State) : (isa.runBlock dAdv t).r rdi = t.r rdi + BitVec.ofNat 64 3 := by
  simp only [dAdv]; rsimp <;> simp [rsi, rdi, rdx]
theorem dAdv_rdx (t : State) : (isa.runBlock dAdv t).r rdx = t.r rdx - BitVec.ofNat 64 4 := by
  simp only [dAdv]; rsimp <;> simp [rsi, rdi, rdx]

theorem decScalarBody_eq : decScalarBody = decQuad ++ decStore ++ dAdv := rfl

theorem dscalar_step (s : State) : DStep s (isa.runBlock decScalarBody s) := by
  rw [decScalarBody_eq, Isa.runBlock_append, Isa.runBlock_append]
  have qa := decQuad_rax s
  have qm := decQuad_mem s
  have qr := fun r hr => decQuad_r s r hr
  have qx := decQuad_x s
  generalize isa.runBlock decQuad s = s1 at qa qm qr qx
  have sm := decStore_mem s1
  have s6 := decStore_x6 s1
  have sx := fun k hk => decStore_x s1 k hk
  have sr := fun r hr => decStore_r s1 r hr
  generalize isa.runBlock decStore s1 = s2 at sm s6 sx sr
  have e : ∀ r, r ∉ [rax, rcx, r10, r11] → s2.r r = s.r r := fun r hr =>
    by rw [sr r (fun h => hr (by simp at h ⊢; rcases h with h | h <;> simp [h])), qr r hr]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [dAdv_mem, sm, qm, qa, qr rdi (by decide), cw_eq, cw_eq, cw_eq, cw_eq, grp_bytes, qOf_eq, qOf_eq, qOf_eq, qOf_eq]
    rfl
  · unfold errOf
    rw [dAdv_x, s6, por_ne, movq_ne, qx, qa, cw_eq, cw_eq, cw_eq, cw_eq, ne_eq, grp_err]
    cases (qok (dchr s 0) && qok (dchr s 1) && qok (dchr s 2) && qok (dchr s 3)) <;> simp
  · rw [dAdv_rsi, e rsi (by decide)]
  · rw [dAdv_rdi, e rdi (by decide)]
  · rw [dAdv_rdx, e rdx (by decide)]
  · rw [dAdv_r _ _ (by decide), e r8 (by decide)]
  · rw [dAdv_r _ _ (by decide), e r9 (by decide)]
  · intro k hk; rw [dAdv_x, sx k (fun h => by simp at h; rcases h with rfl | rfl <;> revert hk <;> decide), qx]
