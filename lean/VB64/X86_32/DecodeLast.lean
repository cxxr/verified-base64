import VB64.X86_32.DecodeSse

/-! # i686 decode: the final quad, related to the AArch64 proof's `lastBytes` and `lastErr` -/

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace VB64.X86_32
open Instr

variable [A : Alphabet]

def np3 (c3 : Byte) : BitVec 32 := (0 - (c3.zeroExtend 32 ^^^ 61)).sshiftRight 31
def np23 (c2 c3 : Byte) : BitVec 32 :=
  (0 - (((c3.zeroExtend 32 <<< 8) ||| c2.zeroExtend 32) ^^^ 0x3D3D)).sshiftRight 31

theorem notPad3_ecx (t : State) : (isa.runBlock notPad3 t).r ecx = np3 (dchr t 3) := by
  simp only [notPad3]; rsimp; simp [ecx, ebx, esi, ea, np3, dchr]
theorem notPad23_ecx (t : State) : (isa.runBlock notPad23 t).r ecx = np23 (dchr t 2) (dchr t 3) := by
  simp only [notPad23]; rsimp; simp [ecx, ebx, esi, ea, np23, dchr]
theorem notPad3_r (t : State) (r : Reg) (hr : r ∉ [ecx, ebx]) : (isa.runBlock notPad3 t).r r = t.r r :=
  r_block _ (by decide) t r hr
theorem notPad23_r (t : State) (r : Reg) (hr : r ∉ [ecx, ebx]) : (isa.runBlock notPad23 t).r r = t.r r :=
  r_block _ (by decide) t r hr
theorem notPad3_mem (t : State) : (isa.runBlock notPad3 t).mem = t.mem := mem_block (by decide) t
theorem notPad23_mem (t : State) : (isa.runBlock notPad23 t).mem = t.mem := mem_block (by decide) t
theorem notPad3_x (t : State) : (isa.runBlock notPad3 t).x = t.x := x_block_all (by decide) t
theorem notPad23_x (t : State) : (isa.runBlock notPad23 t).x = t.x := x_block_all (by decide) t

theorem chkZero_edx (t : State) (m : Nat) :
    (isa.runBlock (chkZero m) t).r edx = t.r edx ||| (t.r eax &&& BitVec.ofNat 32 m &&& ~~~(t.r ecx)) := by
  simp only [chkZero]; rsimp; simp [ecx, ebx, edx, eax]
theorem chkZero_r (t : State) (m : Nat) (r : Reg) (hr : r ∉ [ecx, ebx, edx]) :
    (isa.runBlock (chkZero m) t).r r = t.r r := r_block _ (by simp [chkZero, rIn, writesR, ecx, ebx, edx]) t r hr
theorem chkZero_mem (t : State) (m : Nat) : (isa.runBlock (chkZero m) t).mem = t.mem :=
  mem_block (by simp [chkZero, noStore]) t
theorem chkZero_x (t : State) (m : Nat) : (isa.runBlock (chkZero m) t).x = t.x :=
  x_block_all (by simp [chkZero, xIn, writesX]) t

theorem acceptPad_eax (t : State) :
    (isa.runBlock acceptPad t).r eax = t.r eax ||| (~~~(t.r ecx) &&& 0x80000000) := by
  simp only [acceptPad]; rsimp; simp [ecx, eax]
theorem acceptPad_r (t : State) (r : Reg) (hr : r ∉ [eax, ecx]) : (isa.runBlock acceptPad t).r r = t.r r :=
  r_block _ (by decide) t r hr
theorem acceptPad_mem (t : State) : (isa.runBlock acceptPad t).mem = t.mem := mem_block (by decide) t
theorem acceptPad_x (t : State) : (isa.runBlock acceptPad t).x = t.x := x_block_all (by decide) t

def movEax : List Instr := [mov eax ecx]
def lastTail : List Instr := [mov ebx ecx, add ebx eax, addi ebx 2, addi edi 3]

theorem movEax_eax (t : State) : (isa.runBlock movEax t).r eax = t.r ecx := by
  simp only [movEax]; rsimp; simp [eax]
theorem movEax_r (t : State) (r : Reg) (hr : r ∉ [eax]) : (isa.runBlock movEax t).r r = t.r r :=
  r_block _ (by decide) t r hr
theorem movEax_mem (t : State) : (isa.runBlock movEax t).mem = t.mem := mem_block (by decide) t
theorem movEax_x (t : State) : (isa.runBlock movEax t).x = t.x := x_block_all (by decide) t

theorem lastTail_ebx (t : State) : (isa.runBlock lastTail t).r ebx = t.r ecx + t.r eax + 2 := by
  simp only [lastTail]; rsimp; simp [eax, ebx, ecx, edi]
theorem lastTail_edi (t : State) : (isa.runBlock lastTail t).r edi = t.r edi + BitVec.ofNat 32 3 := by
  simp only [lastTail]; rsimp; simp [eax, ebx, ecx, edi]
theorem lastTail_r (t : State) (r : Reg) (hr : r ∉ [ebx, edi]) : (isa.runBlock lastTail t).r r = t.r r :=
  r_block _ (by decide) t r hr
theorem lastTail_mem (t : State) : (isa.runBlock lastTail t).mem = t.mem := mem_block (by decide) t
theorem lastTail_x (t : State) : (isa.runBlock lastTail t).x = t.x := x_block_all (by decide) t

theorem decLast_split : decLast = [xor eax eax] ++ decChar 0 ++ decChar 1 ++ notPad23 ++ chkZero 15 ++
    decCharA 2 ++ notPad23 ++ acceptPad ++ flagErr ++ notPad3 ++ chkZero 3 ++
    decCharA 3 ++ notPad3 ++ acceptPad ++ flagErr ++ decStore ++
    notPad23 ++ movEax ++ notPad3 ++ lastTail := by
  unfold decLast movEax lastTail
  simp only [List.append_assoc]

def xorEax : List Instr := [xor eax eax]
theorem xorEax_eax (t : State) : (isa.runBlock xorEax t).r eax = 0 := by simp only [xorEax]; rsimp; simp [eax]
theorem xorEax_r (t : State) (r : Reg) (hr : r ∉ [eax]) : (isa.runBlock xorEax t).r r = t.r r :=
  r_block _ (by decide) t r hr
theorem xorEax_mem (t : State) : (isa.runBlock xorEax t).mem = t.mem := mem_block (by decide) t
theorem xorEax_x (t : State) : (isa.runBlock xorEax t).x = t.x := x_block_all (by decide) t

/-- The symbolic values the final quad computes. -/
def lA0 (c0 : Byte) : BitVec 32 := dstep 0 (cw c0)
def lA1 (c0 c1 : Byte) : BitVec 32 := dstep (lA0 c0) (cw c1)
def lA2 (c0 c1 c2 c3 : Byte) : BitVec 32 := dstep (lA1 c0 c1) (cw c2) ||| (~~~(np23 c2 c3) &&& 0x80000000)
def lA3 (c0 c1 c2 c3 : Byte) : BitVec 32 := dstep (lA2 c0 c1 c2 c3) (cw c3) ||| (~~~(np3 c3) &&& 0x80000000)
def lE (c0 c1 c2 c3 : Byte) : BitVec 32 :=
  fl (lA0 c0) ||| fl (lA1 c0 c1) ||| (lA1 c0 c1 &&& BitVec.ofNat 32 15 &&& ~~~(np23 c2 c3)) |||
    fl (lA2 c0 c1 c2 c3) ||| (lA2 c0 c1 c2 c3 &&& BitVec.ofNat 32 3 &&& ~~~(np3 c3)) ||| fl (lA3 c0 c1 c2 c3)

structure LastSym (s s' : State) : Prop where
  mem : s'.mem = s.mem.write (s.r edi)
    [(lA3 (dchr s 0) (dchr s 1) (dchr s 2) (dchr s 3) >>> 16).extractLsb' 0 8,
     (lA3 (dchr s 0) (dchr s 1) (dchr s 2) (dchr s 3) >>> 8).extractLsb' 0 8,
     (lA3 (dchr s 0) (dchr s 1) (dchr s 2) (dchr s 3)).extractLsb' 0 8]
  dx : s'.r edx = s.r edx ||| lE (dchr s 0) (dchr s 1) (dchr s 2) (dchr s 3)
  di : s'.r edi = s.r edi + BitVec.ofNat 32 3
  r : ∀ r, r ∉ [eax, ecx, edx, ebx, edi] → s'.r r = s.r r
  x : s'.x = s.x

set_option maxHeartbeats 2000000 in
theorem last_sym (s : State) : LastSym s (isa.runBlock decLast s) := by
  rw [decLast_split, show [xor eax eax] = xorEax from rfl]
  repeat rw [Isa.runBlock_append]
  have pA : ∀ (t : State) k j, dchr (isa.runBlock (decCharA k) t) j = dchr t j := fun t k j => by
    simp only [dchr, decCharA_mem, decCharA_r t k esi (by decide)]
  have pF : ∀ (t : State) j, dchr (isa.runBlock flagErr t) j = dchr t j := fun t j => by
    simp only [dchr, flagErr_mem, flagErr_r t esi (by decide)]
  have p3 : ∀ (t : State) j, dchr (isa.runBlock notPad3 t) j = dchr t j := fun t j => by
    simp only [dchr, notPad3_mem, notPad3_r t esi (by decide)]
  have p23 : ∀ (t : State) j, dchr (isa.runBlock notPad23 t) j = dchr t j := fun t j => by
    simp only [dchr, notPad23_mem, notPad23_r t esi (by decide)]
  have pZ : ∀ (t : State) m j, dchr (isa.runBlock (chkZero m) t) j = dchr t j := fun t m j => by
    simp only [dchr, chkZero_mem, chkZero_r t m esi (by decide)]
  have pP : ∀ (t : State) j, dchr (isa.runBlock acceptPad t) j = dchr t j := fun t j => by
    simp only [dchr, acceptPad_mem, acceptPad_r t esi (by decide)]
  have pX : ∀ (t : State) j, dchr (isa.runBlock xorEax t) j = dchr t j := fun t j => by
    simp only [dchr, xorEax_mem, xorEax_r t esi (by decide)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp (config := {decide := true}) only [lastTail_mem, notPad3_mem, movEax_mem, notPad23_mem, decStore_mem,
      lastTail_r, notPad3_r, movEax_r, notPad23_r, decStore_r, flagErr_r, acceptPad_r, notPad3_ecx, notPad23_ecx,
      acceptPad_eax, decCharA_eax, decCharA_r, chkZero_r, decChar_eax, decChar_r, xorEax_eax, xorEax_r,
      flagErr_mem, acceptPad_mem, decCharA_mem, chkZero_mem, decChar_mem, xorEax_mem,
      pA, pF, p3, p23, pZ, pP, pX, dchr_decChar', lA3, lA2, lA1, lA0]
  · simp (config := {decide := true}) only [lastTail_r, notPad3_r, movEax_r, notPad23_r, decStore_r,
      flagErr_edx, flagErr_r, acceptPad_r, acceptPad_eax, notPad3_ecx, notPad23_ecx, chkZero_edx, chkZero_r,
      decCharA_eax, decCharA_r, decChar_eax, decChar_edx, decChar_r, xorEax_eax, xorEax_r,
      pA, pF, p3, p23, pZ, pP, pX, dchr_decChar', lE, lA3, lA2, lA1, lA0, BitVec.or_assoc]
  · simp (config := {decide := true}) only [lastTail_edi, notPad3_r, movEax_r, notPad23_r, decStore_r, flagErr_r,
      acceptPad_r, chkZero_r, decCharA_r, decChar_r, xorEax_r]
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [lastTail_r _ _ (by simp [hr]), notPad3_r _ _ (by simp [hr]), movEax_r _ _ (by simp [hr]),
      notPad23_r _ _ (by simp [hr]), decStore_r _ _ (by simp [hr]), flagErr_r _ _ (by simp [hr]),
      acceptPad_r _ _ (by simp [hr]), notPad3_r _ _ (by simp [hr]), decCharA_r _ _ _ (by simp [hr]),
      chkZero_r _ _ _ (by simp [hr]), notPad3_r _ _ (by simp [hr]), flagErr_r _ _ (by simp [hr]),
      acceptPad_r _ _ (by simp [hr]), notPad23_r _ _ (by simp [hr]), decCharA_r _ _ _ (by simp [hr]),
      chkZero_r _ _ _ (by simp [hr]), notPad23_r _ _ (by simp [hr]), decChar_r _ _ _ (by simp [hr]),
      decChar_r _ _ _ (by simp [hr]), xorEax_r _ _ (by simp [hr])]
  · simp only [lastTail_x, notPad3_x, movEax_x, notPad23_x, decStore_x, flagErr_x, acceptPad_x, decCharA_x,
      chkZero_x, decChar_x, xorEax_x]

def lastPre : List Instr := xorEax ++ decChar 0 ++ decChar 1 ++ notPad23 ++ chkZero 15 ++
    decCharA 2 ++ notPad23 ++ acceptPad ++ flagErr ++ notPad3 ++ chkZero 3 ++
    decCharA 3 ++ notPad3 ++ acceptPad ++ flagErr
def lastPost : List Instr := notPad23 ++ movEax ++ notPad3 ++ lastTail

theorem decLast_split3 : decLast = lastPre ++ decStore ++ lastPost := by
  unfold decLast lastPre lastPost xorEax movEax lastTail
  simp only [List.append_assoc]

set_option maxRecDepth 100000 in
/-- The pad count the final quad leaves in ebx. It re-reads chars 2 and 3
    after storing, so it needs the store not to reach them. -/
theorem last_ebx (s : State) (hd : Disj (s.r edi) 3 (s.r esi) 4)
    (hw1 : (s.r edi).toNat + 3 ≤ 2 ^ 32) (hw2 : (s.r esi).toNat + 4 ≤ 2 ^ 32) :
    (isa.runBlock decLast s).r ebx = np3 (dchr s 3) + np23 (dchr s 2) (dchr s 3) + 2 := by
  rw [decLast_split3, Isa.runBlock_append, Isa.runBlock_append]
  have tm : (isa.runBlock lastPre s).mem = s.mem := mem_block (by decide_alphabet) s
  have ti : (isa.runBlock lastPre s).r esi = s.r esi :=
    r_block [eax, ecx, edx, ebx] (by decide_alphabet) s esi (by decide)
  have td : (isa.runBlock lastPre s).r edi = s.r edi :=
    r_block [eax, ecx, edx, ebx] (by decide_alphabet) s edi (by decide)
  generalize isa.runBlock lastPre s = T at tm ti td
  have um := decStore_mem T
  have ui : (isa.runBlock decStore T).r esi = T.r esi := decStore_r T esi (by decide)
  generalize isa.runBlock decStore T = U at um ui
  have hU : ∀ j, j < 4 → dchr U j = dchr s j := by
    intro j hj
    have h := Mem.read_write_disjoint T.mem (T.r esi) (T.r edi) 4
      [(T.r eax >>> 16).extractLsb' 0 8, (T.r eax >>> 8).extractLsb' 0 8, (T.r eax).extractLsb' 0 8]
      (by rw [ti]; omega) (by rw [td]; simp; omega) (by rw [ti, td]; unfold Disj at hd; simp; omega)
    rw [← um] at h
    have := congrArg (fun l => l.getD j 0) h
    simp only [Mem.read_getD _ _ 4 _ hj] at this
    rw [ti] at this
    simp only [dchr, ui, ti]; rw [this, tm]
  rw [lastPost]
  repeat rw [Isa.runBlock_append]
  rw [lastTail_ebx, notPad3_ecx, notPad3_r _ _ (by decide), movEax_eax, notPad23_ecx]
  have e3 : dchr (isa.runBlock movEax (isa.runBlock notPad23 U)) 3 = dchr U 3 := by
    simp only [dchr, notPad23_mem, movEax_mem, notPad23_r _ esi (by decide), movEax_r _ esi (by decide)]
  rw [e3, hU 3 (by omega), hU 2 (by omega)]

/-! ## The symbolic values against the AArch64 proof's spec values -/

def bm32 (b : Bool) : BitVec 32 := if b then BitVec.allOnes 32 else 0

theorem np3_eq (c3 : Byte) : np3 c3 = bm32 (!decide (c3 = padChar)) := by
  rw [padChar_eq]
  by_cases h : c3 = 61
  · subst h; decide
  · simp only [h, decide_false, Bool.not_false, bm32, if_true, np3]; bv_decide

theorem np23_eq (c2 c3 : Byte) : np23 c2 c3 = bm32 (!(decide (c2 = padChar) && decide (c3 = padChar))) := by
  rw [padChar_eq]
  by_cases h2 : c2 = 61 <;> by_cases h3 : c3 = 61
  · subst h2 h3; decide
  · simp only [h2, h3, decide_true, decide_false, Bool.and_false, Bool.not_false, bm32, if_true, np23]; bv_decide
  · simp only [h2, h3, decide_true, decide_false, Bool.false_and, Bool.not_false, bm32, if_true, np23]; bv_decide
  · simp only [h2, h3, decide_false, Bool.false_and, Bool.not_false, bm32, if_true, np23]; bv_decide

theorem cwOf_qOf (b : Bool) (q : BitVec 6) : cwOf b (qOf b q) = cwOf b q := by
  cases b <;> simp [cwOf, qOf]

theorem pad_ok (c : Byte) : decide (c = padChar) = true → qok c = false := by
  intro h; simp at h; subst h; exact VB64.qok_pad

set_option maxHeartbeats 4000000 in
theorem last_bytes_bits (b0 b1 b2 b3 p2 p3 : Bool) (q0 q1 q2 q3 : BitVec 6)
    (h3 : p3 = true → b3 = false) (h2 : p2 = true → b2 = false) :
    let a2 := dstep (dstep (dstep 0 (cwOf b0 q0)) (cwOf b1 q1)) (cwOf b2 q2) ||| (~~~(bm32 (!(p2 && p3))) &&& 0x80000000)
    let A := dstep a2 (cwOf b3 q3) ||| (~~~(bm32 (!p3)) &&& 0x80000000)
    let G := (((((0 : BitVec 64) <<< 6 ||| (qOf b0 q0).setWidth 64) <<< 6 ||| (qOf b1 q1).setWidth 64) <<< 6 |||
      ((qOf b2 q2).setWidth 64 &&& ~~~(X86.bm p3 &&& X86.bm p2))) <<< 6) ||| ((qOf b3 q3).setWidth 64 &&& ~~~(X86.bm p3))
    [(A >>> 16).extractLsb' 0 8, (A >>> 8).extractLsb' 0 8, A.extractLsb' 0 8] =
      leBytes (G >>> 16) 1 ++ leBytes (G >>> 8) 1 ++ leBytes G 1 := by
  simp only [leBytes_one, List.cons_append, List.nil_append, dstep, cwOf, qOf, bm32, X86.bm, List.cons.injEq,
    and_true]
  cases p3 <;> cases p2 <;> cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
    simp at h3 h2 <;> simp only [if_true, if_false, Bool.false_eq_true, Bool.not_true, Bool.not_false,
      Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and] <;> refine ⟨?_, ?_, ?_⟩ <;> bv_decide

theorem last_bytes (c0 c1 c2 c3 : Byte) :
    [(lA3 c0 c1 c2 c3 >>> 16).extractLsb' 0 8, (lA3 c0 c1 c2 c3 >>> 8).extractLsb' 0 8,
      (lA3 c0 c1 c2 c3).extractLsb' 0 8] = VB64.lastBytes c0 c1 c2 c3 := by
  simp only [lA3, lA2, lA1, lA0, cw_eq, np3_eq, np23_eq, VB64.lastBytes, VB64.lastGroup, VB64.lastM2, VB64.lastM3,
    VB64.lastP2, VB64.lastP3, X86.padMask_bm]
  rw [← qOf_eq c0, ← qOf_eq c1, ← qOf_eq c2, ← qOf_eq c3]
  simp only [cwOf_qOf]
  have := last_bytes_bits (qok c0) (qok c1) (qok c2) (qok c3) (decide (c2 = padChar)) (decide (c3 = padChar))
    (qval c0) (qval c1) (qval c2) (qval c3) (pad_ok c3) (pad_ok c2)
  simp only at this
  rw [this]

set_option maxHeartbeats 4000000 in
theorem last_err_bits (b0 b1 b2 b3 p2 p3 : Bool) (q0 q1 q2 q3 : BitVec 6)
    (h3 : p3 = true → b3 = false) (h2 : p2 = true → b2 = false) :
    let P23 := bm32 (!(p2 && p3))
    let P3 := bm32 (!p3)
    let a0 := dstep 0 (cwOf b0 q0)
    let a1 := dstep a0 (cwOf b1 q1)
    let a2 := dstep a1 (cwOf b2 q2) ||| (~~~P23 &&& 0x80000000)
    let a3 := dstep a2 (cwOf b3 q3) ||| (~~~P3 &&& 0x80000000)
    let PP := X86.bm p3 &&& X86.bm p2
    (fl a0 ||| fl a1 ||| (a1 &&& BitVec.ofNat 32 15 &&& ~~~P23) ||| fl a2 ||| (a2 &&& BitVec.ofNat 32 3 &&& ~~~P3) |||
      fl a3) = 0 ↔
      (X86.bm (!b0) ||| X86.bm (!b1) ||| (X86.bm (!b2) &&& ~~~PP) ||| (X86.bm (!b3) &&& ~~~(X86.bm p3)) |||
        ((qOf b1 q1).setWidth 64 &&& 15 &&& PP) ||| (((qOf b2 q2).setWidth 64 &&& ~~~PP) &&& 3 &&& X86.bm p3)) = 0 := by
  simp only [dstep, cwOf, qOf, bm32, X86.bm, fl]
  cases p3 <;> cases p2 <;> cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
    simp at h3 h2 <;> simp only [if_true, if_false, Bool.false_eq_true, Bool.not_true, Bool.not_false,
      Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and] <;> bv_decide

theorem last_err (c0 c1 c2 c3 : Byte) : lE c0 c1 c2 c3 = 0 ↔ VB64.lastErr c0 c1 c2 c3 = 0 := by
  simp only [lE, lA3, lA2, lA1, lA0, cw_eq, np3_eq, np23_eq, VB64.lastErr, VB64.lastM2, VB64.lastP2, VB64.lastP3,
    X86.padMask_bm, X86.clsErr_bm]
  rw [← qOf_eq c1, ← qOf_eq c2]
  simp only [cwOf_qOf]
  have := last_err_bits (qok c0) (qok c1) (qok c2) (qok c3) (decide (c2 = padChar)) (decide (c3 = padChar))
    (qval c0) (qval c1) (qval c2) (qval c3) (pad_ok c3) (pad_ok c2)
  simp only at this
  exact this

theorem last_pads (c2 c3 : Byte) (L : Nat) (hL : L ≤ 3)
    (h : BitVec.ofNat 64 L = 3 + VB64.lastP3 c3 + VB64.lastP2 c2 c3) :
    BitVec.ofNat 32 L = 3 - (np3 c3 + np23 c2 c3 + 2) := by
  simp only [VB64.lastP3, VB64.lastP2, X86.padMask_bm, np3_eq, np23_eq] at h ⊢
  have hv := congrArg BitVec.toNat h
  by_cases h3 : c3 = padChar <;> by_cases h2 : c2 = padChar <;>
    simp [h3, h2, X86.bm, bm32] at hv ⊢ <;>
    (rw [Nat.mod_eq_of_lt (by omega)] at hv; subst hv; decide)

end VB64.X86_32
