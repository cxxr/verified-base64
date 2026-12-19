import VB64.X86_32.EncodeMain
import VB64.X86.DecodeMain

/-! # i686 decode: the scalar character classifier and the 4-char scalar block -/

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace VB64.X86_32
open Instr

variable [A : Alphabet]

def rng (w : BitVec 32) (lo hi base : Nat) : BitVec 32 :=
  let m := ~~~(((BitVec.ofNat 32 (hi - lo) - (w - BitVec.ofNat 32 lo)) ||| (w - BitVec.ofNat 32 lo)).sshiftRight 31)
  (((w - BitVec.ofNat 32 lo) + BitVec.ofNat 32 base) &&& m) ||| (m &&& 0x80000000)

def clsW (w : BitVec 32) : BitVec 32 :=
  rng w 65 90 0 ||| rng w 97 122 26 ||| rng w 48 57 52 ||| rng w char62 char62 62 |||
    rng w char63 char63 63

theorem clsW_eq : ∀ c : Byte, clsW (c.zeroExtend 32) =
    if qok c then (qval c).setWidth 32 ||| 0x80000000 else 0 := by decide_alphabet

abbrev dchr (s : State) (k : Nat) : Byte := s.mem (s.r esi + BitVec.ofNat 32 k)

theorem rngBlk_eax (k lo hi base : Nat) (s : State) :
    (isa.runBlock (rngBlk k lo hi base) s).r eax = s.r eax ||| rng ((dchr s k).zeroExtend 32) lo hi base := by
  simp only [rngBlk]
  rsimp
  simp only [eax, ecx, ebx, esi, ea, dchr, Nat.reduceEqDiff, if_true, if_false, rng]
  generalize (s.mem (s.r 6 + BitVec.ofNat 32 k)) = c
  generalize BitVec.ofNat 32 lo = L; generalize BitVec.ofNat 32 base = B
  generalize BitVec.ofNat 32 (hi - lo) = H; generalize s.r 0 = a
  bv_decide

theorem rngBlk_r (k lo hi base : Nat) (s : State) (r : Reg) (hr : r ∉ [eax, ecx, ebx]) :
    (isa.runBlock (rngBlk k lo hi base) s).r r = s.r r :=
  r_block _ (by simp [rngBlk, rIn, writesR, eax, ecx, ebx]) s r hr
theorem rngBlk_mem (k lo hi base : Nat) (s : State) : (isa.runBlock (rngBlk k lo hi base) s).mem = s.mem :=
  mem_block (by simp [rngBlk, noStore]) s

theorem decCharA_split (k : Nat) : decCharA k = [shli eax 6] ++ rngBlk k 65 90 0 ++
    rngBlk k 97 122 26 ++ rngBlk k 48 57 52 ++ rngBlk k char62 char62 62 ++
    rngBlk k char63 char63 63 := by
  simp [decCharA, runs, List.append_assoc]

def cw (c : Byte) : BitVec 32 := clsW (c.zeroExtend 32)
def dstep (a w : BitVec 32) : BitVec 32 := (a <<< 6) ||| w

theorem decCharA_eax (s : State) (k : Nat) :
    (isa.runBlock (decCharA k) s).r eax = dstep (s.r eax) (cw (dchr s k)) := by
  rw [decCharA_split]
  repeat rw [Isa.runBlock_append]
  have dk : ∀ t lo hi base, dchr (isa.runBlock (rngBlk k lo hi base) t) k = dchr t k := fun t lo hi base => by
    simp only [dchr, rngBlk_mem, rngBlk_r _ _ _ _ t esi (by decide)]
  rw [rngBlk_eax, dk, dk, dk, dk, rngBlk_eax, dk, dk, dk, rngBlk_eax, dk, dk, rngBlk_eax, dk, rngBlk_eax]
  have a0 : (isa.runBlock [shli eax 6] s).r eax = s.r eax <<< 6 := by rsimp; simp [eax]
  have d0 : dchr (isa.runBlock [shli eax 6] s) k = dchr s k := by rsimp; simp [eax, esi, dchr]
  rw [a0, d0, dstep, cw, clsW]
  simp only [BitVec.or_assoc]

theorem decCharA_r (s : State) (k : Nat) (r : Reg) (hr : r ∉ [eax, ecx, ebx]) :
    (isa.runBlock (decCharA k) s).r r = s.r r :=
  r_block _ (by simp [decCharA_split, rngBlk, rIn, writesR, eax, ecx, ebx]) s r hr
theorem decCharA_x (s : State) (k : Nat) : (isa.runBlock (decCharA k) s).x = s.x :=
  x_block_all (by simp [decCharA_split, rngBlk, xIn, writesX]) s
theorem decCharA_mem (s : State) (k : Nat) : (isa.runBlock (decCharA k) s).mem = s.mem :=
  mem_block (by simp [decCharA_split, rngBlk, noStore]) s

/-- 1 when bit 31 (the "accepted" flag) of `a` is clear. -/
def fl (a : BitVec 32) : BitVec 32 := ~~~a >>> 31

theorem flagErr_edx (s : State) : (isa.runBlock flagErr s).r edx = s.r edx ||| fl (s.r eax) := by
  simp only [flagErr]; rsimp; simp [edx, ebx, eax, fl]
theorem flagErr_r (s : State) (r : Reg) (hr : r ∉ [ebx, edx]) : (isa.runBlock flagErr s).r r = s.r r :=
  r_block _ (by decide) s r hr
theorem flagErr_x (s : State) : (isa.runBlock flagErr s).x = s.x := x_block_all (by decide) s
theorem flagErr_mem (s : State) : (isa.runBlock flagErr s).mem = s.mem := mem_block (by decide) s

theorem decChar_eax (s : State) (k : Nat) :
    (isa.runBlock (decChar k) s).r eax = dstep (s.r eax) (cw (dchr s k)) := by
  rw [decChar, Isa.runBlock_append, flagErr_r _ _ (by decide), decCharA_eax]
theorem decChar_edx (s : State) (k : Nat) :
    (isa.runBlock (decChar k) s).r edx = s.r edx ||| fl (dstep (s.r eax) (cw (dchr s k))) := by
  rw [decChar, Isa.runBlock_append, flagErr_edx, decCharA_eax, decCharA_r _ _ _ (by decide)]
theorem decChar_r (s : State) (k : Nat) (r : Reg) (hr : r ∉ [eax, ecx, ebx, edx]) :
    (isa.runBlock (decChar k) s).r r = s.r r :=
  r_block _ (by simp [decChar, decCharA_split, rngBlk, flagErr, rIn, writesR, eax, ecx, ebx, edx]) s r hr
theorem decChar_x (s : State) (k : Nat) : (isa.runBlock (decChar k) s).x = s.x := by
  rw [decChar, Isa.runBlock_append, flagErr_x, decCharA_x]
theorem decChar_mem (s : State) (k : Nat) : (isa.runBlock (decChar k) s).mem = s.mem := by
  rw [decChar, Isa.runBlock_append, flagErr_mem, decCharA_mem]

theorem dchr_decChar (t : State) (k : Nat) : dchr (isa.runBlock (decChar k) t) = dchr t := by
  funext j; simp only [dchr, decChar_mem, decChar_r t k esi (by decide)]

theorem dchr_decChar' (t : State) (k j : Nat) : dchr (isa.runBlock (decChar k) t) j = dchr t j := by
  rw [dchr_decChar]

def cwOf (ok : Bool) (q : BitVec 6) : BitVec 32 := if ok then q.setWidth 32 ||| 0x80000000 else 0
def qOf (ok : Bool) (q : BitVec 6) : BitVec 6 := if ok then q else 0

theorem grp_bytes (b0 b1 b2 b3 : Bool) (q0 q1 q2 q3 : BitVec 6) :
    let g := dstep (dstep (dstep (dstep 0 (cwOf b0 q0)) (cwOf b1 q1)) (cwOf b2 q2)) (cwOf b3 q3)
    [(g >>> 16).extractLsb' 0 8, (g >>> 8).extractLsb' 0 8, g.extractLsb' 0 8] =
      bytesOf (qOf b0 q0 ++ qOf b1 q1 ++ qOf b2 q2 ++ qOf b3 q3) := by
  simp only [bytesOf, List.cons.injEq, and_true]
  simp only [dstep, cwOf, qOf]
  refine ⟨?_, ?_, ?_⟩ <;> cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
    simp only [if_true, if_false, Bool.false_eq_true] <;> bv_decide

theorem grp_err (e : BitVec 32) (b0 b1 b2 b3 : Bool) (q0 q1 q2 q3 : BitVec 6) :
    let a0 := dstep 0 (cwOf b0 q0)
    let a1 := dstep a0 (cwOf b1 q1)
    let a2 := dstep a1 (cwOf b2 q2)
    let a3 := dstep a2 (cwOf b3 q3)
    ((e ||| fl a0 ||| fl a1 ||| fl a2 ||| fl a3) ≠ 0) ↔ (e ≠ 0 ∨ (b0 && b1 && b2 && b3) = false) := by
  simp only [dstep, cwOf, fl]
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp only [if_true, if_false, Bool.false_eq_true,
    Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, or_true, or_false, ne_eq] <;>
    constructor <;> intro h <;> bv_decide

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

theorem decQuad_split : decQuad = [xor eax eax] ++ decChar 0 ++ decChar 1 ++ decChar 2 ++ decChar 3 := rfl

set_option maxRecDepth 100000 in
theorem decQuad_r (s : State) (r : Reg) (hr : r ∉ [eax, ecx, ebx, edx]) :
    (isa.runBlock decQuad s).r r = s.r r :=
  r_block _ (by decide_alphabet) s r hr
set_option maxRecDepth 100000 in
theorem decQuad_x (s : State) : (isa.runBlock decQuad s).x = s.x :=
  x_block_all (by decide_alphabet) s
set_option maxRecDepth 100000 in
theorem decQuad_mem (s : State) : (isa.runBlock decQuad s).mem = s.mem :=
  mem_block (by decide_alphabet) s

theorem decQuad_regs (s : State) :
    let a0 := dstep 0 (cw (dchr s 0))
    let a1 := dstep a0 (cw (dchr s 1))
    let a2 := dstep a1 (cw (dchr s 2))
    let a3 := dstep a2 (cw (dchr s 3))
    (isa.runBlock decQuad s).r eax = a3 ∧
    (isa.runBlock decQuad s).r edx = s.r edx ||| fl a0 ||| fl a1 ||| fl a2 ||| fl a3 := by
  simp only [decQuad_split]
  repeat rw [Isa.runBlock_append]
  have a0 : (isa.runBlock [xor eax eax] s).r eax = 0 := by rsimp; simp [eax]
  have e0 : (isa.runBlock [xor eax eax] s).r edx = s.r edx := by rsimp; simp [eax, edx]
  have d0 : dchr (isa.runBlock [xor eax eax] s) = dchr s := by funext k; rsimp; simp [eax, esi, dchr]
  generalize isa.runBlock [xor eax eax] s = s0 at a0 e0 d0
  refine ⟨?_, ?_⟩
  · rw [decChar_eax, dchr_decChar, decChar_eax, dchr_decChar, decChar_eax, dchr_decChar, decChar_eax, a0, d0]
  · have d0' : ∀ j, dchr s0 j = dchr s j := fun j => congrFun d0 j
    simp only [decChar_edx, decChar_eax, dchr_decChar', a0, e0, d0']

theorem decStore_mem (t : State) : (isa.runBlock decStore t).mem = t.mem.write (t.r edi)
    [(t.r eax >>> 16).extractLsb' 0 8, (t.r eax >>> 8).extractLsb' 0 8, (t.r eax).extractLsb' 0 8] := by
  simp only [decStore]; rsimp; simp only [edi, eax, ebx, ea, leBytes_one, add_ofNat_zero]; simp; rw [write3]
theorem decStore_x (t : State) : (isa.runBlock decStore t).x = t.x := x_block_all (by decide) t
theorem decStore_r (t : State) (r : Reg) (hr : r ∉ [ebx]) : (isa.runBlock decStore t).r r = t.r r :=
  r_block _ (by decide) t r hr

structure DStep (s s' : State) : Prop where
  mem : s'.mem = s.mem.write (s.r edi) (quadBytes (dchr s 0) (dchr s 1) (dchr s 2) (dchr s 3))
  err : s'.r edx ≠ 0 ↔ s.r edx ≠ 0 ∨ (qok (dchr s 0) && qok (dchr s 1) && qok (dchr s 2) && qok (dchr s 3)) = false
  si : s'.r esi = s.r esi + BitVec.ofNat 32 4
  di : s'.r edi = s.r edi + BitVec.ofNat 32 3
  bp : s'.r ebp = s.r ebp - BitVec.ofNat 32 4
  sp : s'.r esp = s.r esp
  x : s'.x = s.x

def dAdv : List Instr := [addi esi 4, addi edi 3, subi ebp 4]
theorem dAdv_mem (t : State) : (isa.runBlock dAdv t).mem = t.mem := mem_block (by decide) t
theorem dAdv_x (t : State) : (isa.runBlock dAdv t).x = t.x := x_block_all (by decide) t
theorem dAdv_r (t : State) (r : Reg) (hr : r ∉ [esi, edi, ebp]) : (isa.runBlock dAdv t).r r = t.r r :=
  r_block _ (by decide) t r hr
theorem dAdv_esi (t : State) : (isa.runBlock dAdv t).r esi = t.r esi + BitVec.ofNat 32 4 := by
  simp only [dAdv]; rsimp; simp [esi, edi, ebp]
theorem dAdv_edi (t : State) : (isa.runBlock dAdv t).r edi = t.r edi + BitVec.ofNat 32 3 := by
  simp only [dAdv]; rsimp; simp [esi, edi, ebp]
theorem dAdv_ebp (t : State) : (isa.runBlock dAdv t).r ebp = t.r ebp - BitVec.ofNat 32 4 := by
  simp only [dAdv]; rsimp; simp [esi, edi, ebp]

theorem decScalarBody_eq : decScalarBody = decQuad ++ decStore ++ dAdv := rfl

theorem dscalar_step (s : State) : DStep s (isa.runBlock decScalarBody s) := by
  rw [decScalarBody_eq, Isa.runBlock_append, Isa.runBlock_append]
  obtain ⟨qa, qe⟩ := decQuad_regs s
  have qm := decQuad_mem s
  have qr := fun r hr => decQuad_r s r hr
  have qx := decQuad_x s
  generalize isa.runBlock decQuad s = s1 at qa qe qm qr qx
  have sm := decStore_mem s1
  have sx := decStore_x s1
  have sr := fun r hr => decStore_r s1 r hr
  generalize isa.runBlock decStore s1 = s2 at sm sx sr
  have e : ∀ r, r ∉ [eax, ecx, ebx, edx] → s2.r r = s.r r := fun r hr =>
    by rw [sr r (fun h => hr (by simp at h ⊢; simp [h])), qr r hr]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [dAdv_mem, sm, qm, qa, qr edi (by decide), cw_eq, cw_eq, cw_eq, cw_eq, grp_bytes, qOf_eq, qOf_eq, qOf_eq,
      qOf_eq]
    rfl
  · rw [dAdv_r _ _ (by decide), sr _ (by decide), qe, cw_eq, cw_eq, cw_eq, cw_eq]
    exact grp_err _ _ _ _ _ _ _ _ _
  · rw [dAdv_esi, e esi (by decide)]
  · rw [dAdv_edi, e edi (by decide)]
  · rw [dAdv_ebp, e ebp (by decide)]
  · rw [dAdv_r _ _ (by decide), e esp (by decide)]
  · rw [dAdv_x, sx, qx]

end VB64.X86_32
