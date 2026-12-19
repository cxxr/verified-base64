import VB64.X86_32.DecodeProof

/-! # i686 decode: the 16-char SSSE3 block and the error fold -/

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace VB64.X86_32
open Instr

variable [A : Alphabet]

/-- The three constants kept in xmm5..xmm7. -/
structure DRegs (s : State) : Prop where
  c5 : s.x 5 = X86.vecOf (X86.splat 0x0f)
  c6 : s.x 6 = X86.vecOf (X86.words 0x0140)
  c7 : s.x 7 = X86.vecOf X86.decPack

/-- The five constants the loop reloads from the stack. -/
structure DStack (s : State) : Prop where
  l16 : loadV s esp 16 = X86.vecOf X86.decLutLo
  l32 : loadV s esp 32 = X86.vecOf X86.decLutHi
  l48 : loadV s esp 48 = X86.vecOf (X86.splat X86.decCmp)
  l64 : loadV s esp 64 = X86.vecOf X86.decLutRoll
  l96 : loadV s esp 96 = X86.vecOf (X86.dwords 0x00011000)

def errX (s : State) : Prop := ∃ i, s.x 4 i ≠ 0

/-- `decSseBody` up to the first store. -/
def decSsePre : List Instr := decSseBody.take (12 + decIndex.length + 7)
def dSseAdv : List Instr := [addi esi 16, addi edi 12, subi ebp 16]
def dStore : List Instr := [storeq edi 0 0, psrldq 0 8, stored edi 8 0]
theorem decSseBody_split : decSseBody = decSsePre ++ dStore ++ dSseAdv := by cases A <;> rfl

theorem decSsePre_x0 (s : State) (hR : DRegs s) (hS : DStack s) :
    (isa.runBlock decSsePre s).x 0 = X86.coreV (loadV s esi 0) := by
  obtain ⟨c5, c6, c7⟩ := hR
  obtain ⟨l16, l32, l48, l64, l96⟩ := hS
  cases A <;>
  · simp only [decSsePre, decSseBody, decIndex, List.cons_append, List.nil_append, List.length, List.take]
    vsimp
    simp only [c5, c6, c7, l16, l32, l48, l64, l96, X86.coreV, X86.valV, X86.hiV, ← X86.cmp_std, ← X86.cmp_url,
      lane_eq]
    simp (config := {decide := true})

theorem decSsePre_x4 (s : State) (hR : DRegs s) (hS : DStack s) :
    (isa.runBlock decSsePre s).x 4 = X86.lane (· ||| ·) (s.x 4) (X86.errV (loadV s esi 0)) := by
  obtain ⟨c5, c6, c7⟩ := hR
  obtain ⟨l16, l32, l48, l64, l96⟩ := hS
  cases A <;>
  · simp only [decSsePre, decSseBody, decIndex, List.cons_append, List.nil_append, List.length, List.take]
    vsimp
    simp only [c5, c6, c7, l16, l32, l48, l64, l96, X86.errV, X86.hiV, lane_eq]
    simp (config := {decide := true})

theorem decSsePre_r (s : State) (r : Reg) : (isa.runBlock decSsePre s).r r = s.r r :=
  r_block [] (by decide_alphabet) s r (by simp)
theorem decSsePre_mem (s : State) : (isa.runBlock decSsePre s).mem = s.mem :=
  mem_block (by decide_alphabet) s
theorem decSsePre_x (s : State) (k : X) (hk : 5 ≤ k.val) : (isa.runBlock decSsePre s).x k = s.x k :=
  x_block [0, 1, 2, 3, 4] (by decide_alphabet) s k (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; intro h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> revert hk <;> decide)

theorem store12 (m : Mem) (a : BitVec 32) (x : V) :
    (m.write (a + BitVec.ofNat 32 0) ((List.ofFn x).take 8)).write (a + BitVec.ofNat 32 8)
      ((List.ofFn (X86.psrldqV x 8)).take 4) = m.write a ((List.ofFn x).take 12) := by
  rw [add_ofNat_zero]
  have e : (List.ofFn x).take 12 = (List.ofFn x).take 8 ++ (List.ofFn (X86.psrldqV x 8)).take 4 := by
    simp [List.ofFn_succ, X86.psrldqV, List.take]
  rw [e, ← Mem.write_append _ _ _ _ (by simp)]
  simp

theorem dStore_mem (t : State) : (isa.runBlock dStore t).mem = t.mem.write (t.r edi) ((List.ofFn (t.x 0)).take 12) := by
  rw [← store12]; simp only [dStore]; vsimp; simp [edi, ea]
theorem dStore_r (t : State) (r : Reg) : (isa.runBlock dStore t).r r = t.r r := r_block [] (by decide) t r (by simp)
theorem dStore_x (t : State) (k : X) (hk : k ≠ 0) : (isa.runBlock dStore t).x k = t.x k :=
  x_block [0] (by decide) t k (by simpa using hk)

theorem dSseAdv_mem (t : State) : (isa.runBlock dSseAdv t).mem = t.mem := mem_block (by decide) t
theorem dSseAdv_x (t : State) : (isa.runBlock dSseAdv t).x = t.x := x_block_all (by decide) t
theorem dSseAdv_r (t : State) (r : Reg) (hr : r ∉ [esi, edi, ebp]) : (isa.runBlock dSseAdv t).r r = t.r r :=
  r_block _ (by decide) t r hr
theorem dSseAdv_esi (t : State) : (isa.runBlock dSseAdv t).r esi = t.r esi + BitVec.ofNat 32 16 := by
  simp only [dSseAdv]; rsimp; simp [esi, edi, ebp]
theorem dSseAdv_edi (t : State) : (isa.runBlock dSseAdv t).r edi = t.r edi + BitVec.ofNat 32 12 := by
  simp only [dSseAdv]; rsimp; simp [esi, edi, ebp]
theorem dSseAdv_ebp (t : State) : (isa.runBlock dSseAdv t).r ebp = t.r ebp - BitVec.ofNat 32 16 := by
  simp only [dSseAdv]; rsimp; simp [esi, edi, ebp]

theorem loadV_read (s : State) : s.mem.read (s.r esi) 16 = List.ofFn (loadV s esi 0) := by
  simp only [Mem.read]; congr 1; funext i; simp only [loadV, add_ofNat_zero]

structure DSseStep (s s' : State) : Prop where
  mem : ∃ out : List Byte, out.length = 12 ∧ s'.mem = s.mem.write (s.r edi) out ∧
    ((s.mem.read (s.r esi) 16).all qok = true → out = decodeBody (s.mem.read (s.r esi) 16))
  err : errX s' ↔ errX s ∨ (s.mem.read (s.r esi) 16).all qok = false
  si : s'.r esi = s.r esi + BitVec.ofNat 32 16
  di : s'.r edi = s.r edi + BitVec.ofNat 32 12
  bp : s'.r ebp = s.r ebp - BitVec.ofNat 32 16
  r : ∀ r, r ∉ [esi, edi, ebp] → s'.r r = s.r r
  xk : ∀ k : X, 5 ≤ k.val → s'.x k = s.x k

theorem dsse_step (s : State) (hR : DRegs s) (hS : DStack s) : DSseStep s (isa.runBlock decSseBody s) := by
  rw [decSseBody_split, Isa.runBlock_append, Isa.runBlock_append]
  have p0 := decSsePre_x0 s hR hS
  have p4 := decSsePre_x4 s hR hS
  have pr := decSsePre_r s
  have pm := decSsePre_mem s
  have px := decSsePre_x s
  generalize isa.runBlock decSsePre s = s1 at p0 p4 pr pm px
  have sm := dStore_mem s1
  have sr := dStore_r s1
  have sx := dStore_x s1
  generalize isa.runBlock dStore s1 = s2 at sm sr sx
  have hv := loadV_read s
  refine ⟨⟨(List.ofFn (X86.coreV (loadV s esi 0))).take 12, by simp, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [dSseAdv_mem, sm, p0, pm, pr]
  · intro hall
    rw [hv] at hall ⊢
    rw [X86.coreV_ok _ ((X86.all_ofFn_qok _).mp hall), X86.dpack_body]
  · unfold errX
    rw [dSseAdv_x, sx 4 (by decide), p4, X86.por_ne, hv]
    have : (∃ i, X86.errV (loadV s esi 0) i ≠ 0) ↔ (List.ofFn (loadV s esi 0)).all qok = false := by
      rw [← Bool.not_eq_true, X86.all_ofFn_qok]
      simp only [X86.errV_lane, ne_eq, X86.errLane_zero, Classical.not_forall]
    rw [this]
  · rw [dSseAdv_esi, sr, pr]
  · rw [dSseAdv_edi, sr, pr]
  · rw [dSseAdv_ebp, sr, pr]
  · intro r hr; rw [dSseAdv_r _ _ hr, sr, pr]
  · intro k hk
    rw [dSseAdv_x, sx k (by rintro rfl; revert hk; decide), px k hk]

/-! ## Folding xmm4 into edx -/

theorem step_pmovmskb (s : State) (d : Reg) (r : X) : step (.pmovmskb d r) s =
    s.setR d (BitVec.ofNat 32 ((List.finRange 16).foldr (fun i acc => (if (s.x r i).msb then 1 else 0) + 2 * acc) 0)) :=
  rfl

def foldMask : List Instr := [pxor 0 0, pcmpeqb 0 4, pmovmskb ecx 0]
def foldRest : List Instr := [movi ebx 0xFFFF, xor ecx ebx, or edx ecx]
theorem decFold_split : decFold = foldMask ++ foldRest := rfl

theorem foldMask_ecx (s : State) : (isa.runBlock foldMask s).r ecx = BitVec.ofNat 32 (X86.maskOf (s.x 4)) := by
  simp only [foldMask]; vsimp; simp only [step_pmovmskb, setR_r, if_true]
  simp (config := {decide := true}) only [setX_x, if_true, if_false, X86.maskOf]
  congr 2; funext i acc; congr 1
  simp only [lane_eq, X86.lane_apply, BitVec.xor_self]
  by_cases h : s.x 4 i = 0
  · rw [h]; decide
  · rw [if_neg (show ¬(0#8 = s.x 4 i) from fun e => h e.symm), if_neg h]; decide
theorem foldMask_r (s : State) (r : Reg) (hr : r ∉ [ecx]) : (isa.runBlock foldMask s).r r = s.r r :=
  r_block _ (by decide) s r hr

theorem maskOf_full (v : V) : (BitVec.ofNat 32 (X86.maskOf v) ^^^ 0xFFFF = 0) ↔ ∀ i, v i = 0 := by
  obtain ⟨h1, h2⟩ := X86.foldr_mask v (List.finRange 16)
  simp only [List.length_finRange] at h1 h2
  have e : (BitVec.ofNat 32 (X86.maskOf v) ^^^ 0xFFFF = 0) ↔ BitVec.ofNat 32 (X86.maskOf v) = 0xFFFF := by
    generalize BitVec.ofNat 32 (X86.maskOf v) = x
    constructor <;> intro h <;> bv_decide
  rw [e, X86.maskOf]
  constructor
  · intro h i
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat] at this
    rw [Nat.mod_eq_of_lt (by omega)] at this
    exact h2.mp (by simpa using this) i (List.mem_finRange i)
  · intro h
    have := h2.mpr (fun i _ => h i)
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]; rw [this]; rfl

theorem decFold_edx (s : State) : ((isa.runBlock decFold s).r edx ≠ 0) ↔ (s.r edx ≠ 0 ∨ errX s) := by
  rw [decFold_split, Isa.runBlock_append]
  have h0 := foldMask_ecx s
  have hr := foldMask_r s
  generalize isa.runBlock foldMask s = t at h0 hr
  simp only [foldRest]; rsimp
  simp (config := {decide := true}) only [ecx, ebx, edx, if_true, if_false]
  rw [show t.r 2 = s.r edx from hr edx (by decide), show t.r 1 = _ from h0]
  have key : (BitVec.ofNat 32 (X86.maskOf (s.x 4)) ^^^ 0xFFFF ≠ 0) ↔ errX s := by
    rw [ne_eq, maskOf_full]; unfold errX
    constructor
    · intro h; exact Classical.byContradiction fun hc => h fun i => Classical.byContradiction fun hi => hc ⟨i, hi⟩
    · rintro ⟨i, hi⟩ h; exact hi (h i)
  rw [← key]
  generalize BitVec.ofNat 32 (X86.maskOf (s.x 4)) ^^^ 0xFFFF = m
  simp only [edx]
  generalize s.r 2 = e
  constructor
  · intro h
    by_cases he : e = 0
    · right; intro hm; apply h; rw [he, hm]; rfl
    · left; exact he
  · rintro (h | h) <;> intro hz <;> apply h <;> bv_decide

theorem decFold_r (s : State) (r : Reg) (hr : r ∉ [ecx, ebx, edx]) : (isa.runBlock decFold s).r r = s.r r :=
  r_block _ (by decide) s r hr
theorem decFold_mem (s : State) : (isa.runBlock decFold s).mem = s.mem := mem_block (by decide) s

end VB64.X86_32
