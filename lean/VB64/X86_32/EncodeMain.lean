import VB64.X86_32.EncodeProof
import VB64.X86.EncodeProof
import VB64.X86_32.Wrap

/-! # i686 encode: the whole functions -/

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace VB64.X86_32
open Instr

def encLen (n : Nat) : Nat := (n + 2) / 3 * 4

/-! ## The SSSE3 block -/

/-- The four constants kept in xmm4..xmm7. -/
structure EncRegs (s : State) : Prop where
  c4 : s.x 4 = X86.vecOf X86.encShuf
  c5 : s.x 5 = X86.vecOf (X86.dwords 0x0fc0fc00)
  c6 : s.x 6 = X86.vecOf (X86.dwords 0x003f03f0)
  c7 : s.x 7 = X86.vecOf (X86.dwords 0x01000010)

/-- The five constants the loop reloads from the stack. -/
structure EncStack (s : State) : Prop where
  l32 : loadV s esp 32 = X86.vecOf (X86.dwords 0x04000040)
  l80 : loadV s esp 80 = X86.vecOf (X86.splat 51)
  l96 : loadV s esp 96 = X86.vecOf (X86.splat 26)
  l112 : loadV s esp 112 = X86.vecOf (X86.splat 13)
  l128 : loadV s esp 128 = X86.vecOf X86.encLut

def encSsePre : List Instr := encSseBody.take 20

theorem encSseBody_split : encSseBody = encSsePre ++ [storeu edi 0 0, addi esi 12, addi edi 16, subi ebp 12] := rfl

theorem encSsePre_x (s : State) (hR : EncRegs s) (hS : EncStack s) :
    (isa.runBlock encSsePre s).x 0 = X86.encCore (loadV s esi 0) := by
  simp only [encSsePre, encSseBody, List.take]
  vsimp
  simp only [hR.c4, hR.c5, hR.c6, hR.c7, hS.l32, hS.l80, hS.l96, hS.l112, hS.l128, X86.encCore, X86.encSx,
    lane_eq]
  simp (config := {decide := true})

theorem encCore_encode (s : State) :
    List.ofFn (X86.encCore (loadV s esi 0)) = VB64.encode (s.mem.read (s.r esi) 12) := by
  apply eq_encode_of _ _ 4 (by simp) (by simp)
  intro i hi j hj hp
  simp only [List.getElem_ofFn]
  rw [show (⟨4 * i + j, by simpa using hp⟩ : Fin 16) = ⟨4 * i + j, by omega⟩ from rfl,
    X86.encCore_grp _ i j hi hj]
  simp only [grp, Mem.read_getD _ _ 12 _ (by omega : 3 * i < 12),
    Mem.read_getD _ _ 12 _ (by omega : 3 * i + 1 < 12), Mem.read_getD _ _ 12 _ (by omega : 3 * i + 2 < 12),
    loadV, add_ofNat_zero]

theorem sse_step (s : State) (hR : EncRegs s) (hS : EncStack s) :
    EncStep 12 s (isa.runBlock encSseBody s) := by
  rw [encSseBody_split, Isa.runBlock_append]
  have hx := encSsePre_x s hR hS
  have hm := mem_block (is := encSsePre) (by decide) s
  have hr := fun r => r_block [] (is := encSsePre) (by decide) s r (by simp)
  have hxk : ∀ k : X, 4 ≤ k.val → (isa.runBlock encSsePre s).x k = s.x k := fun k hk =>
    x_block [0, 1, 2, 3] (is := encSsePre) (by decide) s k (by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro e <;> subst e <;> exact absurd hk (by decide))
  generalize isa.runBlock encSsePre s = s1 at hx hm hr hxk
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · vsimp; rw [hm, hr, add_ofNat_zero, hx, encCore_encode]
  · vsimp; simp [edi, esi, ebp, hr]
  · vsimp; simp [edi, esi, ebp, hr]
  · vsimp; simp [edi, esi, ebp, hr]
  · vsimp; simp [edi, esi, ebp, esp, hr]
  · intro k hk; vsimp; exact hxk k hk

/-! ## The main parts -/

/-- Obligations on the state after the prologue: buffers do not wrap and the
    output does not overlap the input. -/
structure EncPre (s : State) : Prop where
  src : (s.r esi).toNat + (s.r ebp).toNat < 2 ^ 32
  dst : (s.r edi).toNat + encLen (s.r ebp).toNat < 2 ^ 32
  disj : (s.r edi).toNat + encLen (s.r ebp).toNat ≤ (s.r esi).toNat ∨
         (s.r esi).toNat + (s.r ebp).toNat ≤ (s.r edi).toNat

abbrev einp (s₀ : State) : List Byte := s₀.mem.read (s₀.r esi) (s₀.r ebp).toNat

structure EncInv (s₀ : State) (j : Nat) (s : State) : Prop where
  mod3 : j % 3 = 0
  le : j ≤ (s₀.r ebp).toNat
  di : s.r edi = s₀.r edi + BitVec.ofNat 32 (j / 3 * 4)
  si : s.r esi = s₀.r esi + BitVec.ofNat 32 j
  bp : s.r ebp = BitVec.ofNat 32 ((s₀.r ebp).toNat - j)
  sp : s.r esp = s₀.r esp
  mem : s.mem = s₀.mem.write (s₀.r edi) (VB64.encode ((einp s₀).take j))

theorem enc_len_take {s₀ s : State} {j : Nat} (hI : EncInv s₀ j s) :
    (VB64.encode ((einp s₀).take j)).length = j / 3 * 4 := by
  rw [encode_length]; simp; have := hI.mod3; have := hI.le; omega

theorem enc_read {s₀ s : State} {j c : Nat} (hp : EncPre s₀) (hI : EncInv s₀ j s)
    (hc : j + c ≤ (s₀.r ebp).toNat) :
    s.mem.read (s.r esi) c = ((einp s₀).drop j).take c := by
  have hlen := enc_len_take hI
  rw [hI.mem, hI.si, Mem.read_write_disjoint, Mem.read_sub _ _ _ _ _ hc]
  · rw [toNat_add_of_lt (by have := hp.src; omega)]; have := hp.src; omega
  · have := hp.dst; unfold encLen at this; rw [hlen]; omega
  · rw [toNat_add_of_lt (by have := hp.src; omega), hlen]
    have := hp.disj; unfold encLen at this; omega

theorem enc_advance {s₀ s s' : State} {j c : Nat} (hp : EncPre s₀) (hI : EncInv s₀ j s)
    (hc3 : c % 3 = 0) (hc : j + c ≤ (s₀.r ebp).toNat) (hS : EncStep c s s') :
    EncInv s₀ (j + c) s' := by
  have hn := (s₀.r ebp).isLt
  have hlen := enc_len_take hI
  refine ⟨by have := hI.mod3; omega, hc, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hS.edi, hI.di, BitVec.add_assoc, ofNat_add_ofNat]; congr 2; have := hI.mod3; omega
  · rw [hS.esi, hI.si, BitVec.add_assoc, ofNat_add_ofNat]
  · rw [hS.ebp, hI.bp, ofNat_sub_ofNat _ _ (by omega) (by omega)]; congr 1; omega
  · rw [hS.sp, hI.sp]
  · rw [hS.mem, enc_read hp hI hc, hI.di]
    conv => lhs; rw [hI.mem]
    rw [← hlen, Mem.write_append, ← encode_append _ _ (by simp; have := hI.mod3; have := hI.le; omega),
      ← List.take_add]
    have := hp.dst; unfold encLen at this; rw [encode_length, encode_length]; simp
    omega

/-- What the main part leaves behind. -/
def EncDone (s₀ s : State) : Prop :=
  s.mem = s₀.mem.write (s₀.r edi) (VB64.encode (einp s₀)) ∧
  s.r edi = s₀.r edi + BitVec.ofNat 32 (encLen (s₀.r ebp).toNat) ∧ s.r esp = s₀.r esp

theorem enc_tail {s₀ s s' : State} {j r : Nat} (hp : EncPre s₀) (hI : EncInv s₀ j s)
    (hr : j + r = (s₀.r ebp).toNat) (hS : TailStep r s s') : EncDone s₀ s' := by
  have hlen := enc_len_take hI
  refine ⟨?_, ?_, ?_⟩
  · rw [hS.mem, enc_read hp hI (by omega), hI.di]
    conv => lhs; rw [hI.mem]
    rw [← hlen, Mem.write_append, ← encode_append _ _ (by simp; have := hI.mod3; have := hI.le; omega),
      ← List.take_add, show j + r = (s₀.r ebp).toNat from hr, List.take_of_length_le (by simp)]
    · have := hp.dst; unfold encLen at this; have := hI.mod3; have := hI.le
      rw [encode_length, encode_length]; simp; omega
  · rw [hS.edi, hI.di, BitVec.add_assoc, ofNat_add_ofNat]; congr 2; unfold encLen
    have := hI.mod3; omega
  · rw [hS.sp, hI.sp]

theorem enc_scalar_part (s₀ : State) (hp : EncPre s₀) (s : State) (hI : ∃ j, EncInv s₀ j s) :
    isa.Terminates encScalarPart s (EncDone s₀) := by
  have hn := (s₀.r ebp).isLt
  obtain ⟨j, hI⟩ := hI
  apply Isa.seq_rule (fun s => ∃ j, EncInv s₀ j s ∧ (s₀.r ebp).toNat - j < 3)
  · refine (Isa.while_rule (M := isa) (fun k t => EncInv s₀ (j + 3 * k) t) ((s₀.r ebp).toNat + 1) ?_ ?_ 0 s
      (by simpa using hI)).mono ?_
    · intro k s hI ht
      rw [test_geu (by omega) (by omega) hI.bp] at ht; simp at ht; have := hI.le; omega
    · intro k s hI ht
      rw [test_geu (by omega) (by omega) hI.bp] at ht; simp at ht
      apply Isa.block_rule
      have := enc_advance hp hI (by omega) (by have := hI.le; omega) (scalar_step s)
      rwa [show j + 3 * (k + 1) = j + 3 * k + 3 by omega]
    · intro s ⟨k, hk, ht⟩
      refine ⟨_, hk, ?_⟩
      rw [test_geu (by omega) (by have := hk.le; omega) hk.bp] at ht; simp at ht; exact ht
  · intro s ⟨j, hI, hlt⟩
    have hle := hI.le
    apply Isa.ite_rule
    · intro ht
      rw [test_eqi (by omega) (by omega) hI.bp] at ht; simp at ht
      exact Isa.block_rule (enc_tail hp hI (by omega) (tail1_step s))
    · intro hf
      rw [test_eqi (by omega) (by omega) hI.bp] at hf; simp at hf
      apply Isa.ite_rule
      · intro ht
        rw [test_eqi (by omega) (by omega) hI.bp] at ht; simp at ht
        exact Isa.block_rule (enc_tail hp hI (by omega) (tail2_step s))
      · intro hf2
        rw [test_eqi (by omega) (by omega) hI.bp] at hf2; simp at hf2
        apply Isa.block_rule
        have hj : j = (s₀.r ebp).toNat := by omega
        refine ⟨?_, ?_, hI.sp⟩
        · show s.mem = _
          rw [hI.mem, hj, List.take_of_length_le (by simp)]
        · show s.r edi = _
          rw [hI.di, hj]; unfold encLen; have := hI.mod3; congr 2; omega

theorem enc_init (s₀ : State) : EncInv s₀ 0 s₀ :=
  ⟨rfl, by omega, by simp, by simp, by simp, rfl, by simp [Mem.write_nil, VB64.encode]⟩

theorem enc_init_of {s₀ s : State} (hr : s.r = s₀.r) (hm : s.mem = s₀.mem) : EncInv s₀ 0 s :=
  ⟨rfl, by omega, by simp [hr], by simp [hr], by simp [hr], by rw [hr], by simp [hm, Mem.write_nil, VB64.encode]⟩

/-- The stack tables stay readable: the output never reaches the frame. -/
theorem enc_stack {s₀ s : State} {j : Nat} (hp : EncPre s₀) (hI : EncInv s₀ j s)
    (hT : EncStack s₀)
    (hfr : (s₀.r edi).toNat + encLen (s₀.r ebp).toNat ≤ (s₀.r esp).toNat ∨
      (s₀.r esp).toNat + 144 ≤ (s₀.r edi).toNat)
    (hsp : (s₀.r esp).toNat + 144 < 2 ^ 32) : EncStack s := by
  have hlen := enc_len_take hI
  have hd := hp.dst; unfold encLen at hd hfr
  have key : ∀ off, off + 16 ≤ 144 → loadV s esp off = loadV s₀ esp off := by
    intro off ho
    funext i
    have := congrArg (fun l => l.getD i.val 0) (show s.mem.read (s.r esp + BitVec.ofNat 32 off) 16 =
        s₀.mem.read (s₀.r esp + BitVec.ofNat 32 off) 16 by
      rw [hI.mem, hI.sp, Mem.read_write_disjoint]
      · rw [toNat_add_of_lt (by omega)]; omega
      · rw [hlen]; have := hI.le; have := hI.mod3; omega
      · rw [toNat_add_of_lt (by omega), hlen]; have := hI.le; have := hI.mod3; omega)
    simp only [Mem.read_getD _ _ 16 _ i.isLt] at this
    exact this
  exact ⟨by rw [key 32 (by omega), hT.l32], by rw [key 80 (by omega), hT.l80], by rw [key 96 (by omega), hT.l96],
    by rw [key 112 (by omega), hT.l112], by rw [key 128 (by omega), hT.l128]⟩

theorem encRegs_of {s s' : State} (h : ∀ k : X, 4 ≤ k.val → s'.x k = s.x k) (hR : EncRegs s) : EncRegs s' :=
  ⟨by rw [h 4 (by decide), hR.c4], by rw [h 5 (by decide), hR.c5], by rw [h 6 (by decide), hR.c6],
    by rw [h 7 (by decide), hR.c7]⟩

theorem enc_sse_part (s₀ : State) (hp : EncPre s₀) (hT : EncStack s₀)
    (hfr : (s₀.r edi).toNat + encLen (s₀.r ebp).toNat ≤ (s₀.r esp).toNat ∨
      (s₀.r esp).toNat + 144 ≤ (s₀.r edi).toNat)
    (hsp : (s₀.r esp).toNat + 144 < 2 ^ 32) (s₁ : State) (h₁ : EncInv s₀ 0 s₁) (hR₁ : EncRegs s₁) :
    isa.Terminates (.seq (.while (.geu ebp 16) (.block encSseBody)) encScalarPart) s₁ (EncDone s₀) := by
  have hn := (s₀.r ebp).isLt
  apply Isa.seq_rule (fun s => ∃ j, EncInv s₀ j s) _ (fun s h => enc_scalar_part s₀ hp s h)
  refine (Isa.while_rule (M := isa) (fun k t => EncInv s₀ (12 * k) t ∧ EncRegs t) ((s₀.r ebp).toNat + 1) ?_ ?_ 0 s₁
    (by simpa using And.intro h₁ hR₁)).mono ?_
  · rintro k s ⟨hI, -⟩ ht
    rw [test_geu (by omega) (by omega) hI.bp] at ht; simp at ht; have := hI.le; omega
  · rintro k s ⟨hI, hR⟩ ht
    rw [test_geu (by omega) (by omega) hI.bp] at ht; simp at ht
    apply Isa.block_rule
    have hS := sse_step s hR (enc_stack hp hI hT hfr hsp)
    have := enc_advance hp hI (by omega) (by omega) hS
    exact ⟨by rwa [show 12 * (k + 1) = 12 * k + 12 by omega], encRegs_of hS.xk hR⟩
  · rintro s ⟨k, ⟨hk, -⟩, _⟩; exact ⟨_, hk⟩

/-! ## The whole functions -/

/-- Caller obligations, in terms of the cdecl arguments `dst, src, n` on the
    stack: buffers do not wrap, the output does not overlap the input, and
    neither buffer overlaps the stack frame `[esp - F, esp + 16)` the
    function uses. -/
structure EncPre32 (tbls : List (List Byte)) (s : State) : Prop where
  stack : StackOk tbls s
  src : (arg s 1).toNat + (arg s 2).toNat < 2 ^ 32
  dst : (arg s 0).toNat + encLen (arg s 2).toNat < 2 ^ 32
  disj : Disj (arg s 0) (encLen (arg s 2).toNat) (arg s 1) (arg s 2).toNat
  fsrc : Disj (arg s 1) (arg s 2).toNat (s.r esp - BitVec.ofNat 32 (frameSize tbls)) (frameSize tbls + 16)
  fdst : Disj (arg s 0) (encLen (arg s 2).toNat) (s.r esp - BitVec.ofNat 32 (frameSize tbls))
    (frameSize tbls + 16)

/-- The postcondition of both encoders. -/
def EncPost (tbls : List (List Byte)) (s s' : State) : Prop :=
  s'.r eax = BitVec.ofNat 32 (encLen (arg s 2).toNat) ∧
  (∃ junk : List Byte, junk.length = frameSize tbls ∧
    s'.mem = (s.mem.write (s.r esp - BitVec.ofNat 32 (frameSize tbls)) junk).write (arg s 0)
      (VB64.encode (s.mem.read (arg s 1) (arg s 2).toNat))) ∧
  preserved s' = preserved s

theorem sp_lo_toNat (tbls : List (List Byte)) (s : State) (hk : StackOk tbls s) :
    (s.r esp - BitVec.ofNat 32 (frameSize tbls)).toNat = (s.r esp).toNat - frameSize tbls := by
  have := hk.lo; rw [BitVec.toNat_sub]; simp; unfold frameSize at this ⊢; omega

/-- From a main part that ends in `EncDone`, the whole function. -/
theorem enc_framed (tbls : List (List Byte)) (main : P)
    (hl : ∀ l ∈ tbls, l.length = 16) (hn : tbls.length < 2 ^ 20)
    (hpush : (tbls.reverse.flatMap pushTbl).all (rIn [esp]) = true)
    (s : State) (hp : EncPre32 tbls s)
    (hmain : ∀ t, EncPre t → t = isa.runBlock (prologue tbls ++ []) s → isa.Terminates main t (EncDone t)) :
    isa.Terminates (framed tbls [] [] main) s (EncPost tbls s) := by
  have hk := hp.stack
  obtain ⟨p0, p1, p7, p6, p5⟩ := prologue_facts tbls [] hl hn (by decide) (by decide) hpush s
  generalize ht : isa.runBlock (prologue tbls ++ []) s = t at p0 p1 p7 p6 p5
  have hlo := sp_lo_toNat tbls s hk
  have hlen := flatten_len tbls hl
  have hfl : (tbls.flatten ++ saveBytes s).length = frameSize tbls := by
    simp [saveBytes, hlen, frameSize]; omega
  have hF := hk.lo; have hH := hk.hi
  have hF16 : 16 ≤ frameSize tbls := by unfold frameSize; omega
  have hpt : EncPre t := by
    have := hp.src; have := hp.dst; have := hp.disj; unfold Disj at *
    exact ⟨by rw [p6, p5]; omega, by rw [p7, p5]; omega, by rw [p7, p6, p5]; omega⟩
  have hin : einp t = s.mem.read (arg s 1) (arg s 2).toNat := by
    have := hp.fsrc; unfold Disj at this
    simp only [einp, p6, p5, p1]
    rw [Mem.read_write_disjoint]
    · have := hp.src; omega
    · rw [hfl, hlo]; omega
    · rw [hfl, hlo]; omega
  have := framed_correct tbls [] [] main hl hn (by decide) (by decide) hpush (by decide) (by decide) s hk
    (EncDone t) (ht ▸ hmain t hpt ht.symm) (by
      intro u ⟨um, _, usp⟩
      refine ⟨by rw [usp, p0], ?_⟩
      rw [ht, um, Mem.read_write_disjoint]
      · have : (s.r esp - 16).toNat = (s.r esp).toNat - 16 := by
          rw [BitVec.toNat_sub]; simp; unfold frameSize at hF; omega
        rw [this]; omega
      · rw [encode_length]; simp; have := hp.dst; unfold encLen at this; rw [p7, p5]; omega
      · have := hp.fdst; unfold Disj at this
        have : (s.r esp - 16).toNat = (s.r esp).toNat - 16 := by
          rw [BitVec.toNat_sub]; simp; unfold frameSize at hF; omega
        rw [this, encode_length]; simp; unfold encLen at *; rw [p7, p5]; rw [hlo] at *; omega)
  refine this.mono ?_
  rintro v ⟨hpres, u, ⟨um, udi, usp⟩, vm, veax⟩
  refine ⟨?_, ⟨_, hfl, ?_⟩, hpres⟩
  · rw [veax]; simp only [Isa.runBlock, retState]; rsimp
    simp only [eax, ecx, edi] at udi p7 ⊢
    simp only [if_true, udi, p7, p5]
    have := hp.dst
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_add]; omega
  · rw [vm, um, p1, hin, p7]

theorem encodeSsse3_eq : encodeSsse3 = framed encTbls [] []
    (.seq (.block encResident) (.seq (.while (.geu ebp 16) (.block encSseBody)) encScalarPart)) := by
  simp [encodeSsse3, encodeWith, framed]

theorem encodeScalar_eq : encodeScalar = framed [] [] [] encScalarPart := by
  simp [encodeScalar, encodeWith, framed]

theorem flatten_read (tbls : List (List Byte)) (hl : ∀ l ∈ tbls, l.length = 16) (rest : List Byte)
    (i : Nat) (hi : i < tbls.length) : ((tbls.flatten ++ rest).drop (16 * i)).take 16 = tbls[i] := by
  induction tbls generalizing i with
  | nil => simp at hi
  | cons l ls ih =>
    have h16 := hl l (by simp)
    cases i with
    | zero => simp [h16]
    | succ i =>
      simp only [List.flatten_cons, List.append_assoc]
      rw [show 16 * (i + 1) = l.length + 16 * i by omega, ← List.drop_drop, List.drop_left]
      exact ih (fun l h => hl l (by simp [h])) i (by simpa using hi)

/-- Functional correctness of `vb64_encode_i686`: it terminates, returns the
    encoded length in eax, writes exactly the spec's encoding at dst, changes
    nothing else but its own stack frame, and restores the callee-saved
    registers. -/
theorem encodeScalar_correct (s : State) (hp : EncPre32 [] s) :
    isa.Terminates encodeScalar s (EncPost [] s) := by
  rw [encodeScalar_eq]
  exact enc_framed [] _ (by simp) (by decide) (by decide) s hp (fun t hpt _ =>
    enc_scalar_part t hpt t ⟨0, enc_init t⟩)

/-- Functional correctness of `vb64_encode_i686_ssse3`. -/
theorem encodeSsse3_correct (s : State) (hp : EncPre32 encTbls s) :
    isa.Terminates encodeSsse3 s (EncPost encTbls s) := by
  rw [encodeSsse3_eq]
  have hl : ∀ l ∈ encTbls, l.length = 16 := by decide
  have hk := hp.stack
  obtain ⟨p0, p1, p7, p6, p5⟩ := prologue_facts encTbls [] hl (by decide) (by decide) (by decide) (by decide) s
  apply enc_framed encTbls _ hl (by decide) (by decide) s hp
  intro t hpt ht
  rw [← ht] at p0 p1 p7 p6 p5
  have hlo := sp_lo_toNat encTbls s hk
  have hF := hk.lo; have hH := hk.hi
  have hfs : frameSize encTbls = 160 := rfl
  rw [hfs] at hlo hF
  have hl9 : encTbls.length = 9 := rfl
  have tsp : (t.r esp).toNat = (s.r esp).toNat - 160 := by rw [p0, hfs, hlo]
  have tbl : ∀ (i : Nat) (hi : i < 9), loadV t esp (16 * i) = X86.vecOf (encTbls[i]'(by rw [hl9]; exact hi)) := by
    intro i hi
    apply loadV_of_read
    rw [p1, p0, hfs]
    rw [Mem.read_write_inside _ _ _ _ _ (16 * i)]
    · exact flatten_read encTbls hl _ i (by rw [hl9]; exact hi)
    · have := flatten_len encTbls hl; simp [saveBytes, this, hl9]; omega
    · rfl
    · have := flatten_len encTbls hl; simp [saveBytes, this, hl9]
  have hT : EncStack t :=
    ⟨tbl 2 (by decide), tbl 5 (by decide), tbl 6 (by decide), tbl 7 (by decide), tbl 8 (by decide)⟩
  have hfr : (t.r edi).toNat + encLen (t.r ebp).toNat ≤ (t.r esp).toNat ∨
      (t.r esp).toNat + 144 ≤ (t.r edi).toNat := by
    have := hp.fdst; unfold Disj at this; rw [hfs, hlo] at this; rw [tsp, p7, p5]; omega
  apply Isa.seq_rule (fun s₁ => EncInv t 0 s₁ ∧ EncRegs s₁)
  · apply Isa.block_rule
    have hr : (isa.runBlock encResident t).r = t.r := by
      funext r; exact r_block [] (by decide) t r (by simp)
    have hm : (isa.runBlock encResident t).mem = t.mem := mem_block (by decide) t
    refine ⟨enc_init_of hr hm, ?_⟩
    have l0 := tbl 0 (by decide); have l1 := tbl 1 (by decide)
    have l3 := tbl 3 (by decide); have l4 := tbl 4 (by decide)
    constructor <;> (simp only [encResident]; vsimp) <;> simp
    · exact l0
    · exact l1
    · exact l3
    · exact l4
  · rintro s₁ ⟨h₁, hR₁⟩
    exact enc_sse_part t hpt hT hfr (by rw [tsp]; omega) s₁ h₁ hR₁

end VB64.X86_32
