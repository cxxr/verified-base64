import VB64.X86_32.DecodeLast

/-! # i686 decode: the whole functions -/

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace VB64.X86_32
open Instr

variable [A : Alphabet]

/-- Obligations on the state after the prologue: buffers do not wrap and the
    output (of capacity `decCap pad n`) does not overlap the input. -/
structure DecPre (pad : Bool) (s : State) : Prop where
  src : (s.r esi).toNat + (s.r ebp).toNat < 2 ^ 32
  dst : (s.r edi).toNat + decCap pad (s.r ebp).toNat < 2 ^ 32
  disj : (s.r edi).toNat + decCap pad (s.r ebp).toNat ≤ (s.r esi).toNat ∨
         (s.r esi).toNat + (s.r ebp).toNat ≤ (s.r edi).toNat

abbrev dinp (s₀ : State) : List Byte := s₀.mem.read (s₀.r esi) (s₀.r ebp).toNat

/-- The scalar code keeps its error flag in edx; the SSE loop also in xmm4. -/
def errD (s : State) : Prop := s.r edx ≠ 0
def errS (s : State) : Prop := s.r edx ≠ 0 ∨ errX s

/-- `j` chars are done. The loops leave at least `r` for the final group. -/
structure DecInv (r : Nat) (E : State → Prop) (s₀ : State) (j : Nat) (W : List Byte) (s : State) : Prop where
  mod4 : j % 4 = 0
  le : j + r ≤ (s₀.r ebp).toNat
  di : s.r edi = s₀.r edi + BitVec.ofNat 32 (j / 4 * 3)
  si : s.r esi = s₀.r esi + BitVec.ofNat 32 j
  bp : s.r ebp = BitVec.ofNat 32 ((s₀.r ebp).toNat - j)
  sp : s.r esp = s₀.r esp
  wlen : W.length = j / 4 * 3
  mem : s.mem = s₀.mem.write (s₀.r edi) W
  wok : ((dinp s₀).take j).all qok = true → W = VB64.decodeBody ((dinp s₀).take j)
  err : E s ↔ ((dinp s₀).take j).all qok = false

theorem dec_read {pad : Bool} {r : Nat} {E} {s₀ s : State} {j c : Nat} {W : List Byte} (hp : DecPre pad s₀)
    (hI : DecInv r E s₀ j W s)
    (hc : j + c ≤ (s₀.r ebp).toNat) :
    s.mem.read (s.r esi) c = ((dinp s₀).drop j).take c := by
  rw [hI.mem, hI.si, Mem.read_write_disjoint, Mem.read_sub _ _ _ _ _ hc]
  · rw [toNat_add_of_lt (by have := hp.src; omega)]; have := hp.src; omega
  · have := hp.dst; have := decCap_ge pad (s₀.r ebp).toNat; rw [hI.wlen]; have := hI.mod4; omega
  · rw [toNat_add_of_lt (by have := hp.src; omega), hI.wlen]
    have := hp.disj; have := decCap_ge pad (s₀.r ebp).toNat; have := hI.mod4; omega

theorem read4 (s : State) : s.mem.read (s.r esi) 4 = [dchr s 0, dchr s 1, dchr s 2, dchr s 3] := by
  simp [Mem.read, List.ofFn_succ, dchr]

theorem scalar_advance {pad : Bool} {r : Nat} {s₀ s s' : State} {j : Nat} {W : List Byte} (hp : DecPre pad s₀)
    (hI : DecInv r errD s₀ j W s) (hc : j + 4 + r ≤ (s₀.r ebp).toNat) (hS : DStep s s') :
    DecInv r errD s₀ (j + 4) (W ++ quadBytes (dchr s 0) (dchr s 1) (dchr s 2) (dchr s 3)) s' := by
  have hn := (s₀.r ebp).isLt
  have hrd := dec_read hp hI (c := 4) (by omega)
  rw [read4] at hrd
  refine ⟨by have := hI.mod4; omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hS.di, hI.di, BitVec.add_assoc, ofNat_add_ofNat]
    congr 2; have := hI.mod4; omega
  · rw [hS.si, hI.si, BitVec.add_assoc, ofNat_add_ofNat]
  · rw [hS.bp, hI.bp, ofNat_sub_ofNat _ _ (by omega) (by omega)]
    congr 1
  · rw [hS.sp, hI.sp]
  · rw [List.length_append, hI.wlen, quadBytes_length]; have := hI.mod4; omega
  · rw [hS.mem, hI.di, hI.mem, ← hI.wlen, Mem.write_append]
    simp [hI.wlen]; have := hp.dst; have := decCap_ge pad (s₀.r ebp).toNat; have := hI.mod4; omega
  · intro hall
    rw [VB64.all_take_add, Bool.and_eq_true] at hall
    rw [take_add_chunk, decodeBody_append _ _ (by simp; have := hI.mod4; omega), ← hI.wok hall.1, ← hrd]
    simp [VB64.decodeBody]
  · unfold errD
    rw [VB64.all_take_add, ← hrd, Bool.and_eq_false_iff, ← hI.err, hS.err]
    simp only [errD, List.all_cons, List.all_nil, Bool.and_true, Bool.and_assoc]

theorem sse_advance {pad : Bool} {r : Nat} {s₀ s s' : State} {j : Nat} {W : List Byte} (hp : DecPre pad s₀)
    (hI : DecInv r errS s₀ j W s) (hc : j + 16 + r ≤ (s₀.r ebp).toNat) (hS : DSseStep s s') :
    ∃ W', DecInv r errS s₀ (j + 16) W' s' := by
  have hn := (s₀.r ebp).isLt
  have hrd := dec_read hp hI (c := 16) (by omega)
  obtain ⟨out, hlen, hm, hok⟩ := hS.mem
  refine ⟨W ++ out, by have := hI.mod4; omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hS.di, hI.di, BitVec.add_assoc, ofNat_add_ofNat]
    congr 2; have := hI.mod4; omega
  · rw [hS.si, hI.si, BitVec.add_assoc, ofNat_add_ofNat]
  · rw [hS.bp, hI.bp, ofNat_sub_ofNat _ _ (by omega) (by omega)]
    congr 1
  · rw [hS.r esp (by decide), hI.sp]
  · rw [List.length_append, hI.wlen, hlen]; have := hI.mod4; omega
  · rw [hm, hI.di, hI.mem, ← hI.wlen, Mem.write_append]
    rw [hlen, hI.wlen]; have := hp.dst; have := decCap_ge pad (s₀.r ebp).toNat; have := hI.mod4; omega
  · intro hall
    rw [VB64.all_take_add, Bool.and_eq_true] at hall
    rw [take_add_chunk, decodeBody_append _ _ (by simp; have := hI.mod4; omega), ← hI.wok hall.1,
      hok (by rw [hrd]; exact hall.2), hrd]
  · have he : errS s' ↔ errS s ∨ (s.mem.read (s.r esi) 16).all qok = false := by
      unfold errS; rw [hS.err, hS.r edx (by decide)]; exact or_assoc.symm
    rw [VB64.all_take_add, ← hrd, Bool.and_eq_false_iff, ← hI.err, he]

/-! ## Finishing -/

def FinalPre (pad : Bool) (s₀ s : State) : Prop :=
  ∃ W : List Byte, W.length ≤ decCap pad (s₀.r ebp).toNat ∧ s.mem = s₀.mem.write (s₀.r edi) W ∧
    s.r esp = s₀.r esp ∧
    match dec pad (dinp s₀) with
    | some out => out <+: W ∧ s.r edx = 0 ∧ s.r edi - s₀.r edi - s.r ebx = BitVec.ofNat 32 out.length
    | none => s.r edx ≠ 0

structure DLastStep (s s' : State) : Prop where
  mem : s'.mem = s.mem.write (s.r edi) (VB64.lastBytes (dchr s 0) (dchr s 1) (dchr s 2) (dchr s 3))
  err : s'.r edx ≠ 0 ↔ s.r edx ≠ 0 ∨ VB64.lastErr (dchr s 0) (dchr s 1) (dchr s 2) (dchr s 3) ≠ 0
  di : s'.r edi = s.r edi + BitVec.ofNat 32 3
  bx : s'.r ebx = np3 (dchr s 3) + np23 (dchr s 2) (dchr s 3) + 2
  sp : s'.r esp = s.r esp

theorem or_ne_zero (e x : BitVec 32) : (e ||| x ≠ 0) ↔ (e ≠ 0 ∨ x ≠ 0) := by
  constructor
  · intro h; by_cases he : e = 0
    · right; intro hx; apply h; rw [he, hx]; rfl
    · left; exact he
  · rintro (h | h) <;> intro hz <;> apply h <;> bv_decide

theorem dlast_step (s : State) (hd : Disj (s.r edi) 3 (s.r esi) 4)
    (hw1 : (s.r edi).toNat + 3 ≤ 2 ^ 32) (hw2 : (s.r esi).toNat + 4 ≤ 2 ^ 32) :
    DLastStep s (isa.runBlock decLast s) := by
  have hL := last_sym s
  refine ⟨?_, ?_, hL.di, last_ebx s hd hw1 hw2, hL.r esp (by decide)⟩
  · rw [hL.mem, last_bytes]
  · rw [hL.dx, or_ne_zero, ne_eq, ne_eq, ne_eq, last_err]

theorem last_finish {s₀ s s' : State} {j : Nat} {W : List Byte} (hp : DecPre true s₀)
    (hI : DecInv 4 errD s₀ j W s) (hj : j + 4 = (s₀.r ebp).toNat) (hL : DLastStep s s') : FinalPre true s₀ s' := by
  have hn := (s₀.r ebp).isLt
  have hcap : decCap true (s₀.r ebp).toNat = (s₀.r ebp).toNat / 4 * 3 := rfl
  have hrd := dec_read hp hI (c := 4) (by omega)
  rw [read4] at hrd
  have hsplit : dinp s₀ = (dinp s₀).take j ++ [dchr s 0, dchr s 1, dchr s 2, dchr s 3] := by
    have e : ((dinp s₀).drop j).take 4 = (dinp s₀).drop j := List.take_of_length_le (by simp; omega)
    rw [hrd, e, List.take_append_drop]
  have hdec := decode_split ((dinp s₀).take j) (by simp; have := hI.mod4; omega)
    (dchr s 0) (dchr s 1) (dchr s 2) (dchr s 3)
  rw [← hsplit] at hdec
  have hspec := VB64.last_spec (dchr s 0) (dchr s 1) (dchr s 2) (dchr s 3)
  refine ⟨W ++ VB64.lastBytes (dchr s 0) (dchr s 1) (dchr s 2) (dchr s 3), ?_, ?_, ?_, ?_⟩
  · rw [List.length_append, hI.wlen, VB64.lastBytes_eq]; simp [bytesOf]; have := hI.mod4; omega
  · rw [hL.mem, hI.di, hI.mem, ← hI.wlen, Mem.write_append]
    simp [VB64.lastBytes, hI.wlen]; have := hp.dst; have := hI.mod4; omega
  · rw [hL.sp, hI.sp]
  · rw [show dec true (dinp s₀) = VB64.decode (dinp s₀) from rfl, hdec]
    cases hall : ((dinp s₀).take j).all qok
    · simp only [if_false, Bool.false_eq_true]
      exact hL.err.mpr (Or.inl (hI.err.mpr hall))
    · simp only [if_true]
      have hW := hI.wok hall
      have hok : ¬s.r edx ≠ 0 := fun h => by have := hI.err.mp h; simp [hall] at this
      cases hl : decodeLast (dchr s 0) (dchr s 1) (dchr s 2) (dchr s 3) with
      | none =>
        simp only [Option.map_none]
        refine hL.err.mpr (Or.inr ?_)
        intro h0; have := hspec.1.mp h0; simp [hl] at this
      | some o =>
        simp only [Option.map_some]
        have h0 : VB64.lastErr (dchr s 0) (dchr s 1) (dchr s 2) (dchr s 3) = 0 := hspec.1.mpr (by simp [hl])
        obtain ⟨hpre, hlen⟩ := hspec.2 o hl
        have hol : o.length ≤ 3 := by
          have := hpre.length_le; rw [VB64.lastBytes_eq] at this; simpa [bytesOf] using this
        refine ⟨?_, ?_, ?_⟩
        · rw [hW, List.prefix_append_right_inj]; exact hpre
        · exact Classical.byContradiction fun h => by
            rcases hL.err.mp h with h | h
            · exact hok h
            · exact h h0
        · rw [hL.di, hL.bx, hI.di, List.length_append, decodeBody_length,
            List.length_take, Nat.min_eq_left (by simp; omega), ← ofNat_add_ofNat,
            last_pads _ _ _ hol hlen]
          generalize BitVec.ofNat 32 (j / 4 * 3) = a
          generalize np3 (dchr s 3) = p; generalize np23 (dchr s 2) (dchr s 3) = q
          generalize s₀.r edi = d
          bv_decide

theorem errmask0 (x : BitVec 32) : ((0 - x) ||| x).sshiftRight 31 = if x = 0 then 0 else BitVec.allOnes 32 := by
  by_cases h : x = 0
  · subst h; decide
  · rw [if_neg h]; bv_decide

/-! ## The main parts -/

/-- The 4-char loop, which stops with at least `r` and fewer than `4 + r` chars left. -/
theorem dec_scalar_loop {pad : Bool} {r K : Nat} (hK : K = 4 + r) (hr : r ≤ 4) {s₀ : State} (hp : DecPre pad s₀)
    (s : State) (h : ∃ j W, DecInv r errD s₀ j W s) :
    isa.Terminates (.while (.geu ebp K) (.block decScalarBody)) s
      (fun s => ∃ j W, DecInv r errD s₀ j W s ∧ (s₀.r ebp).toNat - j < K) := by
  have hn := (s₀.r ebp).isLt
  obtain ⟨j, W, hI⟩ := h
  refine (Isa.while_rule (M := isa) (fun k s => ∃ W, DecInv r errD s₀ (j + 4 * k) W s) ((s₀.r ebp).toNat + 1)
    ?_ ?_ 0 s ⟨W, by simpa using hI⟩).mono ?_
  · rintro k s ⟨W, hI⟩ ht
    rw [test_geu (by omega) (by omega) hI.bp] at ht; simp at ht; have := hI.le; omega
  · rintro k s ⟨W, hI⟩ ht
    rw [test_geu (by omega) (by omega) hI.bp] at ht; simp at ht
    apply Isa.block_rule
    have := scalar_advance hp hI (by have := hI.le; omega) (dscalar_step s)
    rw [show j + 4 * k + 4 = j + 4 * (k + 1) by omega] at this
    exact ⟨_, this⟩
  · rintro s ⟨k, ⟨W, hk⟩, ht⟩
    refine ⟨_, _, hk, ?_⟩
    rw [test_geu (by omega) (by have := hk.le; omega) hk.bp] at ht; simp at ht; exact ht

theorem dec_scalar_part {s₀ : State} (hp : DecPre true s₀) (hn4 : (s₀.r ebp).toNat % 4 = 0) (s : State)
    (h : ∃ j W, DecInv 4 errD s₀ j W s) : isa.Terminates decScalarPart s (FinalPre true s₀) := by
  apply Isa.seq_rule _ (dec_scalar_loop rfl (by decide) hp s h)
  rintro s ⟨j, W, hI, hlt⟩
  apply Isa.block_rule
  have := hI.le; have := hI.mod4
  have hcap : decCap true (s₀.r ebp).toNat = (s₀.r ebp).toNat / 4 * 3 := rfl
  have hsrc := hp.src; have hdst := hp.dst; have hdj := hp.disj
  have hsi : (s.r esi).toNat = (s₀.r esi).toNat + j := by rw [hI.si, toNat_add_of_lt (by omega)]
  have hdi : (s.r edi).toNat = (s₀.r edi).toNat + j / 4 * 3 := by rw [hI.di, toNat_add_of_lt (by omega)]
  exact last_finish hp hI (by omega) (dlast_step s (by unfold Disj; rw [hsi, hdi]; omega)
    (by rw [hdi]; omega) (by rw [hsi]; omega))

theorem decInv_frame {r : Nat} {E E' : State → Prop} {s₀ s s' : State} {j : Nat} {W : List Byte}
    (hr : ∀ r, r ∉ [ecx, ebx, edx] → s'.r r = s.r r) (hm : s'.mem = s.mem) (he : E' s' ↔ E s)
    (hI : DecInv r E s₀ j W s) : DecInv r E' s₀ j W s' := by
  refine ⟨hI.mod4, hI.le, ?_, ?_, ?_, ?_, hI.wlen, ?_, hI.wok, ?_⟩
  · rw [hr edi (by decide), hI.di]
  · rw [hr esi (by decide), hI.si]
  · rw [hr ebp (by decide), hI.bp]
  · rw [hr esp (by decide), hI.sp]
  · rw [hm, hI.mem]
  · rw [he, hI.err]

theorem dec_init (E : State → Prop) {r : Nat} {s₀ : State} (hr : r ≤ (s₀.r ebp).toNat) (he : ¬E s₀) :
    DecInv r E s₀ 0 [] s₀ := by
  refine ⟨rfl, by omega, by simp, by simp, by simp, rfl, rfl, by rw [Mem.write_nil], ?_, ?_⟩
  · intro _; simp [VB64.decodeBody]
  · simp [he]

/-- The stack tables stay readable: the output never reaches the frame. -/
theorem dec_stack {pad : Bool} {r : Nat} {E} {s₀ s : State} {j : Nat} {W : List Byte} (hp : DecPre pad s₀)
    (hI : DecInv r E s₀ j W s) (hT : DStack s₀)
    (hfr : (s₀.r edi).toNat + decCap pad (s₀.r ebp).toNat ≤ (s₀.r esp).toNat ∨
      (s₀.r esp).toNat + 128 ≤ (s₀.r edi).toNat)
    (hsp : (s₀.r esp).toNat + 128 < 2 ^ 32) : DStack s := by
  have hd := hp.dst; have hge := decCap_ge pad (s₀.r ebp).toNat
  have hw := hI.wlen; have := hI.le; have := hI.mod4
  have key : ∀ off, off + 16 ≤ 128 → loadV s esp off = loadV s₀ esp off := by
    intro off ho
    funext i
    have := congrArg (fun l => l.getD i.val 0) (show s.mem.read (s.r esp + BitVec.ofNat 32 off) 16 =
        s₀.mem.read (s₀.r esp + BitVec.ofNat 32 off) 16 by
      rw [hI.mem, hI.sp, Mem.read_write_disjoint]
      · rw [toNat_add_of_lt (by omega)]; omega
      · rw [hw]; omega
      · rw [toNat_add_of_lt (by omega), hw]; omega)
    simp only [Mem.read_getD _ _ 16 _ i.isLt] at this
    exact this
  exact ⟨by rw [key 16 (by omega), hT.l16], by rw [key 32 (by omega), hT.l32], by rw [key 48 (by omega), hT.l48],
    by rw [key 64 (by omega), hT.l64], by rw [key 96 (by omega), hT.l96]⟩

theorem dregs_of {s s' : State} (h : ∀ k : X, 5 ≤ k.val → s'.x k = s.x k) (hR : DRegs s) : DRegs s' :=
  ⟨by rw [h 5 (by decide), hR.c5], by rw [h 6 (by decide), hR.c6], by rw [h 7 (by decide), hR.c7]⟩

/-- What the SSSE3 loop needs from the prologue. -/
structure SsePre (pad : Bool) (s₀ : State) : Prop where
  stack : DStack s₀
  regs : DRegs s₀
  x4 : s₀.x 4 = fun _ => 0
  fr : (s₀.r edi).toNat + decCap pad (s₀.r ebp).toNat ≤ (s₀.r esp).toNat ∨
    (s₀.r esp).toNat + 128 ≤ (s₀.r edi).toNat
  sp : (s₀.r esp).toNat + 128 < 2 ^ 32

/-- The SSSE3 loop and the error fold, then any scalar code that takes over
    from the invariant. -/
theorem dec_sse_part {pad : Bool} {r K : Nat} (hK : K = 16 + r) (s₀ : State) (hp : DecPre pad s₀)
    (hS : SsePre pad s₀) (h0 : s₀.r edx = 0) (hr : r ≤ (s₀.r ebp).toNat) (hr4 : r ≤ 4) {rest : P} {Q : State → Prop}
    (hrest : ∀ s, (∃ j W, DecInv r errD s₀ j W s) → isa.Terminates rest s Q) :
    isa.Terminates (.seq (.while (.geu ebp K) (.block decSseBody)) (.seq (.block decFold) rest)) s₀ Q := by
  have hn := (s₀.r ebp).isLt
  have he : ¬errS s₀ := by unfold errS errX; rw [h0, hS.x4]; simp
  apply Isa.seq_rule (fun s => ∃ j W, DecInv r errS s₀ j W s)
  · refine (Isa.while_rule (M := isa) (fun k t => (∃ W, DecInv r errS s₀ (16 * k) W t) ∧ DRegs t)
      ((s₀.r ebp).toNat + 1) ?_ ?_ 0 s₀ ⟨⟨[], by simpa using dec_init errS hr he⟩, hS.regs⟩).mono ?_
    · rintro k s ⟨⟨W, hI⟩, -⟩ ht
      rw [test_geu (by omega) (by omega) hI.bp] at ht; simp at ht; have := hI.le; omega
    · rintro k s ⟨⟨W, hI⟩, hR⟩ ht
      rw [test_geu (by omega) (by omega) hI.bp] at ht; simp at ht
      apply Isa.block_rule
      have hS := dsse_step s hR (dec_stack hp hI hS.stack hS.fr hS.sp)
      obtain ⟨W', hI'⟩ := sse_advance hp hI (by have := hI.le; omega) hS
      rw [show 16 * k + 16 = 16 * (k + 1) by omega] at hI'
      exact ⟨⟨W', hI'⟩, dregs_of hS.xk hR⟩
    · rintro s ⟨k, ⟨⟨W, hk⟩, -⟩, -⟩; exact ⟨_, _, hk⟩
  · rintro s ⟨j, W, hI⟩
    apply Isa.seq_rule (fun s => ∃ j W, DecInv r errD s₀ j W s) _ hrest
    apply Isa.block_rule
    exact ⟨j, W, decInv_frame (decFold_r s) (decFold_mem s) (by unfold errD; rw [decFold_edx]; rfl) hI⟩

/-! ## The whole functions -/

def decPost : List Instr := [sub eax ebx, mov ecx edx, neg ecx, or ecx edx, sari ecx 31, or eax ecx]

theorem decodeWith_eq (tbls : List (List Byte)) (setup : List Instr) (main : P) :
    decodeWith tbls setup main = framed tbls ([xor edx edx, xor ebx ebx] ++ setup) decPost
      (.ite (.aligned4 ebp) (.ite (.eqi ebp 0) (.block []) main) (.block decBad)) := by
  simp [decodeWith, framed, decFinal, decPost, List.append_assoc]

/-- Caller obligations, in terms of the cdecl arguments `dst, src, n` on the
    stack: buffers do not wrap, the output (of capacity `decCap pad n`) does not
    overlap the input, and neither buffer overlaps the stack frame
    `[esp - F, esp + 16)` the function uses. -/
structure DecPre32 (pad : Bool) (tbls : List (List Byte)) (s : State) : Prop where
  stack : StackOk tbls s
  src : (arg s 1).toNat + (arg s 2).toNat < 2 ^ 32
  dst : (arg s 0).toNat + decCap pad (arg s 2).toNat < 2 ^ 32
  disj : Disj (arg s 0) (decCap pad (arg s 2).toNat) (arg s 1) (arg s 2).toNat
  fsrc : Disj (arg s 1) (arg s 2).toNat (s.r esp - BitVec.ofNat 32 (frameSize tbls)) (frameSize tbls + 16)
  fdst : Disj (arg s 0) (decCap pad (arg s 2).toNat) (s.r esp - BitVec.ofNat 32 (frameSize tbls))
    (frameSize tbls + 16)

/-- The postcondition of the decoders. `dec true` is `VB64.decode` and
    `dec false` is `VB64.decodeRaw`. -/
def DecPost (pad : Bool) (tbls : List (List Byte)) (s s' : State) : Prop :=
  (∃ W : List Byte, W.length ≤ decCap pad (arg s 2).toNat ∧
    (∃ junk : List Byte, junk.length = frameSize tbls ∧
      s'.mem = (s.mem.write (s.r esp - BitVec.ofNat 32 (frameSize tbls)) junk).write (arg s 0) W) ∧
    match dec pad (s.mem.read (arg s 1) (arg s 2).toNat) with
    | some out => out <+: W ∧ s'.r eax = BitVec.ofNat 32 out.length
    | none => s'.r eax = BitVec.allOnes 32) ∧
  preserved s' = preserved s

theorem post_eax (u : State) (a : BitVec 32) :
    (isa.runBlock decPost (retState u a)).r eax =
      (u.r edi - a - u.r ebx) ||| ((0 - u.r edx) ||| u.r edx).sshiftRight 31 := by
  simp only [decPost, retState]; rsimp
  simp (config := {decide := true}) only [eax, ecx, edx, ebx, edi, if_true, if_false]

/-- From a body that ends in `FinalPre`, the whole function. -/
theorem dec_framed (pad : Bool) (tbls : List (List Byte)) (ini : List Instr) (body : P)
    (hl : ∀ l ∈ tbls, l.length = 16) (hn : tbls.length < 2 ^ 20)
    (hpush : (tbls.reverse.flatMap pushTbl).all (rIn [esp]) = true)
    (hw : ini.all (rIn [eax, ecx, edx, ebx]) = true) (hs : ini.all noStore = true)
    (s : State) (hp : DecPre32 pad tbls s)
    (hbody : ∀ t, DecPre pad t → t = isa.runBlock (prologue tbls ++ ini) s → isa.Terminates body t (FinalPre pad t)) :
    isa.Terminates (framed tbls ini decPost body) s (DecPost pad tbls s) := by
  have hk := hp.stack
  obtain ⟨p0, p1, p7, p6, p5⟩ := prologue_facts tbls _ hl hn hw hs hpush s
  generalize ht : isa.runBlock (prologue tbls ++ ini) s = t at p0 p1 p7 p6 p5
  have hlo := sp_lo_toNat tbls s hk
  have hlen := flatten_len tbls hl
  have hfl : (tbls.flatten ++ saveBytes s).length = frameSize tbls := by
    simp [saveBytes, hlen, frameSize]; omega
  have hF := hk.lo; have hH := hk.hi
  have hF16 : 16 ≤ frameSize tbls := by unfold frameSize; omega
  have hpt : DecPre pad t := by
    have := hp.src; have := hp.dst; have := hp.disj; unfold Disj at *
    exact ⟨by rw [p6, p5]; omega, by rw [p7, p5]; omega, by rw [p7, p6, p5]; omega⟩
  have hin : dinp t = s.mem.read (arg s 1) (arg s 2).toNat := by
    have := hp.fsrc; unfold Disj at this
    simp only [dinp, p6, p5, p1]
    rw [Mem.read_write_disjoint]
    · have := hp.src; omega
    · rw [hfl, hlo]; omega
    · rw [hfl, hlo]; omega
  have := framed_correct tbls _ decPost _ hl hn hw hs hpush (by decide) (by decide) s hk
    (FinalPre pad t) (by rw [ht]; exact hbody t hpt ht.symm) (by
      intro u ⟨W, hW, um, usp, _⟩
      refine ⟨by rw [usp, p0], ?_⟩
      have h16 : (s.r esp - 16).toNat = (s.r esp).toNat - 16 := by
        rw [BitVec.toNat_sub]; simp; unfold frameSize at hF; omega
      rw [p5] at hW
      rw [ht, um, Mem.read_write_disjoint]
      · rw [h16]; omega
      · have := hp.dst; rw [p7]; omega
      · have := hp.fdst; unfold Disj at this
        rw [h16, p7]; rw [hlo] at this; omega)
  refine this.mono ?_
  rintro v ⟨hpres, u, ⟨W, hW, um, usp, hd⟩, vm, veax⟩
  refine ⟨⟨W, by rw [p5] at hW; exact hW, ⟨_, hfl, by rw [vm, um, p1, p7]⟩, ?_⟩, hpres⟩
  rw [← hin, veax, post_eax, ← p7]
  revert hd
  cases dec pad (dinp t) with
  | none =>
    intro he
    rw [errmask0, if_neg he]
    bv_decide
  | some out =>
    rintro ⟨hpr, h0, hx⟩
    refine ⟨hpr, ?_⟩
    rw [errmask0, if_pos h0, hx]
    simp

/-- The padded decoders check the length first, and `main` gets a nonempty
    multiple of 4. -/
theorem decodeWith_correct (tbls : List (List Byte)) (setup : List Instr) (main : P)
    (hl : ∀ l ∈ tbls, l.length = 16) (hn : tbls.length < 2 ^ 20)
    (hpush : (tbls.reverse.flatMap pushTbl).all (rIn [esp]) = true)
    (hw : ([xor edx edx, xor ebx ebx] ++ setup).all (rIn [eax, ecx, edx, ebx]) = true)
    (hs : ([xor edx edx, xor ebx ebx] ++ setup).all noStore = true)
    (hsr : setup.all (rIn []) = true)
    (s : State) (hp : DecPre32 true tbls s)
    (hmain : ∀ t, DecPre true t → t = isa.runBlock (prologue tbls ++ ([xor edx edx, xor ebx ebx] ++ setup)) s →
      t.r edx = 0 → 4 ≤ (t.r ebp).toNat → (t.r ebp).toNat % 4 = 0 → isa.Terminates main t (FinalPre true t)) :
    isa.Terminates (decodeWith tbls setup main) s (DecPost true tbls s) := by
  rw [decodeWith_eq]
  apply dec_framed true tbls _ _ hl hn hpush hw hs s hp
  intro t hpt ht
  have hz : t.r edx = 0 ∧ t.r ebx = 0 := by
    rw [ht, Isa.runBlock_append, Isa.runBlock_append, r_block [] hsr _ _ (by simp), r_block [] hsr _ _ (by simp)]
    constructor <;> (rsimp; simp [edx, ebx])
  obtain ⟨tdx, tbx⟩ := hz
  have hn32 := (t.r ebp).isLt
  have tx : t.r ebp = BitVec.ofNat 32 (t.r ebp).toNat := by simp
  apply Isa.ite_rule
  · intro ha
    rw [test_aligned4 hn32 tx] at ha; simp at ha
    apply Isa.ite_rule
    · intro hz
      rw [test_eqi (by omega) hn32 tx] at hz; simp at hz
      apply Isa.block_rule
      refine ⟨[], by simp, by simp [Isa.runBlock, Mem.write_nil], rfl, ?_⟩
      have hi : dinp t = [] := by simp [dinp, Mem.read, hz]
      rw [hi]; simp only [dec, if_true, VB64.decode, show isa.runBlock [] t = t from rfl]
      refine ⟨List.prefix_refl _, tdx, ?_⟩
      simp [tbx]
    · intro hz
      rw [test_eqi (by omega) hn32 tx] at hz; simp at hz
      exact hmain t hpt ht tdx (by omega) ha
  · intro ha
    rw [test_aligned4 hn32 tx] at ha; simp at ha
    apply Isa.block_rule
    have hnone : dec true (dinp t) = none := decode_mod _ (by simpa using ha)
    have bm : (isa.runBlock decBad t).mem = t.mem := mem_block (by decide) t
    have br : ∀ r, r ∉ [edx] → (isa.runBlock decBad t).r r = t.r r := fun r hr => r_block _ (by decide) t r hr
    have b2 : (isa.runBlock decBad t).r edx = 1 := by simp only [decBad]; rsimp; simp [edx]
    refine ⟨[], by simp, by rw [bm, Mem.write_nil], br esp (by decide), ?_⟩
    rw [hnone]; show (isa.runBlock decBad t).r edx ≠ 0
    rw [b2]; decide

/-- Functional correctness of `vb64_decode_i686`. It terminates; it writes
    only within the destination's capacity `decCap true n` (and its own stack
    frame); on valid input it writes the spec's decoding at dst and returns
    its length; on invalid input (`VB64.decode` gives `none`) it returns -1;
    and it restores the callee-saved registers. -/
theorem decodeScalar_correct (s : State) (hp : DecPre32 true [] s) :
    isa.Terminates decodeScalar s (DecPost true [] s) := by
  apply decodeWith_correct [] [] _ (by simp) (by decide) (by decide) (by decide) (by decide) (by decide) s hp
  intro t hpt _ h0 h4 hn4
  exact dec_scalar_part hpt hn4 t ⟨0, [], dec_init errD h4 (by unfold errD; simp [h0])⟩

/-- The prologue's tables and `decResident` set up the SSSE3 loop. -/
theorem dec_sse_setup {pad : Bool} (ini : List Instr) (hw : ini.all (rIn [eax, ecx, edx, ebx]) = true)
    (hs : ini.all noStore = true) (s : State) (hp : DecPre32 pad decTbls s) {t : State}
    (ht : t = isa.runBlock (prologue decTbls ++ (ini ++ decResident)) s) : SsePre pad t := by
  have hl : ∀ l ∈ decTbls, l.length = 16 := by decide_alphabet
  have hk := hp.stack
  obtain ⟨p0, p1, p7, p6, p5⟩ := prologue_facts decTbls ini hl (by decide_alphabet) hw hs (by decide_alphabet) s
  have hlo := sp_lo_toNat decTbls s hk
  have hF := hk.lo; have hH := hk.hi
  have hfs : frameSize decTbls = 144 := rfl
  have hl8 : decTbls.length = 8 := rfl
  rw [hfs] at hlo hF
  rw [← List.append_assoc, Isa.runBlock_append] at ht
  generalize ht0 : isa.runBlock (prologue decTbls ++ ini) s = t0 at ht p0 p1 p7 p6 p5
  have tr : t.r = t0.r := by rw [ht]; funext r; exact r_block [] (by decide) t0 r (by simp)
  have tm : t.mem = t0.mem := by rw [ht]; exact mem_block (by decide) t0
  have t0sp : (t0.r esp).toNat = (s.r esp).toNat - 144 := by rw [p0, hfs, hlo]
  have tsp : (t.r esp).toNat = (s.r esp).toNat - 144 := by rw [tr, t0sp]
  have tbl : ∀ (i : Nat) (hi : i < 8), loadV t0 esp (16 * i) = X86.vecOf (decTbls[i]'(by rw [hl8]; exact hi)) := by
    intro i hi
    apply loadV_of_read
    rw [p1, p0, hfs]
    rw [Mem.read_write_inside _ _ _ _ _ (16 * i)]
    · exact flatten_read decTbls hl _ i (by rw [hl8]; exact hi)
    · have := flatten_len decTbls hl; simp [saveBytes, this, hl8]; omega
    · rfl
    · have := flatten_len decTbls hl; simp [saveBytes, this, hl8]
  have tload : ∀ off, loadV t esp off = loadV t0 esp off := by
    intro off; funext i; simp only [loadV, tr, tm]
  refine ⟨⟨by rw [tload]; exact tbl 1 (by decide), by rw [tload]; exact tbl 2 (by decide),
    by rw [tload]; exact tbl 3 (by decide), by rw [tload]; exact tbl 4 (by decide),
    by rw [tload]; exact tbl 6 (by decide)⟩, ?_, ?_, ?_, by rw [tsp]; omega⟩
  · have l0 := tbl 0 (by decide); have l5 := tbl 5 (by decide); have l7 := tbl 7 (by decide)
    rw [ht]
    constructor <;> (simp only [decResident]; vsimp) <;> simp
    · exact l0
    · exact l5
    · exact l7
  · rw [ht]; simp only [decResident]; vsimp; simp; funext i; simp [lane_eq, X86.lane]
  · have := hp.fdst; unfold Disj at this; rw [hfs, hlo] at this
    rw [tsp, tr, p7, p5]; omega

/-- Functional correctness of `vb64_decode_i686_ssse3`, with the same
    guarantees as `decodeScalar_correct`. -/
theorem decodeSsse3_correct (s : State) (hp : DecPre32 true decTbls s) :
    isa.Terminates decodeSsse3 s (DecPost true decTbls s) := by
  apply decodeWith_correct decTbls decResident _ (by decide_alphabet) (by decide_alphabet) (by decide_alphabet)
    (by decide) (by decide) (by decide) s hp
  intro t hpt ht h0 h4 hn4
  exact dec_sse_part rfl t hpt (dec_sse_setup _ (by decide) (by decide) s hp ht) h0 h4 (by decide)
    (dec_scalar_part hpt hn4)

end VB64.X86_32
