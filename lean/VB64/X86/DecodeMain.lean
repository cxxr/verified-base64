import VB64.X86.DecodeSse
import VB64.X86.DecodeLast

/-! # x86-64 decode: the whole functions -/

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace VB64.X86
open Instr

variable [A : Alphabet]

/-- Caller obligations: buffers do not wrap and the output (of capacity
    `decCap pad n`) does not overlap the input. -/
structure DecPre (pad : Bool) (s : State) : Prop where
  src : (s.r rsi).toNat + (s.r rdx).toNat < 2 ^ 64
  dst : (s.r rdi).toNat + decCap pad (s.r rdx).toNat < 2 ^ 64
  disj : (s.r rdi).toNat + decCap pad (s.r rdx).toNat ≤ (s.r rsi).toNat ∨
         (s.r rsi).toNat + (s.r rdx).toNat ≤ (s.r rdi).toNat

abbrev dinp (s₀ : State) : List Byte := s₀.mem.read (s₀.r rsi) (s₀.r rdx).toNat

/-- `j` chars are done. The loops leave at least `r` for the final group. -/
structure DecInv (r : Nat) (s₀ : State) (j : Nat) (W : List Byte) (s : State) : Prop where
  mod4 : j % 4 = 0
  le : j + r ≤ (s₀.r rdx).toNat
  n4 : r ≠ 0 → (s₀.r rdx).toNat % 4 = 0
  di : s.r rdi = s₀.r rdi + BitVec.ofNat 64 (j / 4 * 3)
  si : s.r rsi = s₀.r rsi + BitVec.ofNat 64 j
  dx : s.r rdx = BitVec.ofNat 64 ((s₀.r rdx).toNat - j)
  d8 : s.r r8 = s₀.r rdi
  wlen : W.length = j / 4 * 3
  mem : s.mem = s₀.mem.write (s₀.r rdi) W
  wok : ((dinp s₀).take j).all qok = true → W = VB64.decodeBody ((dinp s₀).take j)
  err : errOf s ↔ ((dinp s₀).take j).all qok = false

theorem dec_read {s₀ s : State} {j c : Nat} {W : List Byte} {pad : Bool} {r : Nat} (hp : DecPre pad s₀) (hI : DecInv r s₀ j W s)
    (hc : j + c ≤ (s₀.r rdx).toNat) :
    s.mem.read (s.r rsi) c = ((dinp s₀).drop j).take c := by
  rw [hI.mem, hI.si, Mem.read_write_disjoint, Mem.read_sub _ _ _ _ _ hc]
  · rw [toNat_add_of_lt (by have := hp.src; omega)]; have := hp.src; omega
  · have := hp.dst; have := decCap_ge pad (s₀.r rdx).toNat; rw [hI.wlen]; have := hI.mod4; omega
  · rw [toNat_add_of_lt (by have := hp.src; omega), hI.wlen]
    have := hp.disj; have := decCap_ge pad (s₀.r rdx).toNat; have := hI.mod4; omega

theorem read4 (s : State) : s.mem.read (s.r rsi) 4 = [dchr s 0, dchr s 1, dchr s 2, dchr s 3] := by
  simp [Mem.read, List.ofFn_succ, dchr]

theorem scalar_advance {s₀ s s' : State} {j : Nat} {W : List Byte} {pad : Bool} {r : Nat} (hp : DecPre pad s₀) (hI : DecInv r s₀ j W s)
    (hc : j + 4 + r ≤ (s₀.r rdx).toNat) (hS : DStep s s') :
    DecInv r s₀ (j + 4) (W ++ quadBytes (dchr s 0) (dchr s 1) (dchr s 2) (dchr s 3)) s' := by
  have hn := (s₀.r rdx).isLt
  have hrd := dec_read hp hI (c := 4) (by omega)
  rw [read4] at hrd
  refine ⟨by have := hI.mod4; omega, by omega, hI.n4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hS.di, hI.di, BitVec.add_assoc, ofNat_add_ofNat]
    congr 2; have := hI.mod4; omega
  · rw [hS.si, hI.si, BitVec.add_assoc, ofNat_add_ofNat]
  · rw [hS.dx, hI.dx, ofNat_sub_ofNat _ _ (by omega) (by omega)]
    congr 1
  · rw [hS.d8, hI.d8]
  · rw [List.length_append, hI.wlen, quadBytes_length]; have := hI.mod4; omega
  · rw [hS.mem, hI.di, hI.mem, ← hI.wlen, Mem.write_append]
    simp [hI.wlen]; have := hp.dst; have := decCap_ge pad (s₀.r rdx).toNat; have := hI.mod4; omega
  · intro hall
    rw [VB64.all_take_add, Bool.and_eq_true] at hall
    rw [take_add_chunk, decodeBody_append _ _ (by simp; have := hI.mod4; omega), ← hI.wok hall.1, ← hrd]
    simp [VB64.decodeBody]
  · rw [VB64.all_take_add, ← hrd, Bool.and_eq_false_iff, ← hI.err, hS.err]
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_assoc]

theorem sse_advance {s₀ s s' : State} {j : Nat} {W : List Byte} {pad : Bool} {r : Nat} (hp : DecPre pad s₀) (hI : DecInv r s₀ j W s)
    (hc : j + 16 + r ≤ (s₀.r rdx).toNat) (hS : DSseStep s s') :
    ∃ W', DecInv r s₀ (j + 16) W' s' := by
  have hn := (s₀.r rdx).isLt
  have hrd := dec_read hp hI (c := 16) (by omega)
  obtain ⟨out, hlen, hm, hok⟩ := hS.mem
  refine ⟨W ++ out, by have := hI.mod4; omega, by omega, hI.n4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hS.di, hI.di, BitVec.add_assoc, ofNat_add_ofNat]
    congr 2; have := hI.mod4; omega
  · rw [hS.si, hI.si, BitVec.add_assoc, ofNat_add_ofNat]
  · rw [hS.dx, hI.dx, ofNat_sub_ofNat _ _ (by omega) (by omega)]
    congr 1
  · rw [hS.d8, hI.d8]
  · rw [List.length_append, hI.wlen, hlen]; have := hI.mod4; omega
  · rw [hm, hI.di, hI.mem, ← hI.wlen, Mem.write_append]
    rw [hlen, hI.wlen]; have := hp.dst; have := decCap_ge pad (s₀.r rdx).toNat; have := hI.mod4; omega
  · intro hall
    rw [VB64.all_take_add, Bool.and_eq_true] at hall
    rw [take_add_chunk, decodeBody_append _ _ (by simp; have := hI.mod4; omega), ← hI.wok hall.1,
      hok (by rw [hrd]; exact hall.2), hrd]
  · rw [VB64.all_take_add, ← hrd, Bool.and_eq_false_iff, ← hI.err, hS.err]

/-! ## Finishing -/

def FinalPre (pad : Bool) (s₀ s : State) : Prop :=
  ∃ W : List Byte, W.length ≤ decCap pad (s₀.r rdx).toNat ∧ s.mem = s₀.mem.write (s₀.r rdi) W ∧
    s.r r8 = s₀.r rdi ∧
    match dec pad (dinp s₀) with
    | some out => out <+: W ∧ ¬errOf s ∧ s.r rdi - s.r r8 - s.r r9 = BitVec.ofNat 64 out.length
    | none => errOf s

theorem last_finish {s₀ s s' : State} {j : Nat} {W : List Byte} (hp : DecPre true s₀) (hI : DecInv 4 s₀ j W s)
    (hj : j + 4 = (s₀.r rdx).toNat) (hL : DLastStep s s') : FinalPre true s₀ s' := by
  have hn := (s₀.r rdx).isLt
  have hcap : decCap true (s₀.r rdx).toNat = (s₀.r rdx).toNat / 4 * 3 := rfl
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
  · rw [hL.d8, hI.d8]
  · rw [show dec true (dinp s₀) = VB64.decode (dinp s₀) from rfl, hdec]
    cases hall : ((dinp s₀).take j).all qok
    · simp only [if_false, Bool.false_eq_true]
      exact hL.err.mpr (Or.inl (hI.err.mpr hall))
    · simp only [if_true]
      have hW := hI.wok hall
      have hok : ¬errOf s := fun h => by have := hI.err.mp h; simp [hall] at this
      cases hl : decodeLast (dchr s 0) (dchr s 1) (dchr s 2) (dchr s 3) with
      | none =>
        simp only [Option.map_none]
        refine hL.err.mpr (Or.inr ?_)
        intro h0; have := hspec.1.mp h0; simp [hl] at this
      | some o =>
        simp only [Option.map_some]
        have h0 : VB64.lastErr (dchr s 0) (dchr s 1) (dchr s 2) (dchr s 3) = 0 := hspec.1.mpr (by simp [hl])
        obtain ⟨hpre, hlen⟩ := hspec.2 o hl
        refine ⟨?_, fun h => ?_, ?_⟩
        · rw [hW, List.prefix_append_right_inj]; exact hpre
        · rcases hL.err.mp h with h | h
          · exact hok h
          · exact h h0
        · rw [hL.di, hL.d8, hL.d9, hI.di, hI.d8, List.length_append, decodeBody_length,
            List.length_take, Nat.min_eq_left (by simp; omega), ← ofNat_add_ofNat, hlen]
          generalize BitVec.ofNat 64 (j / 4 * 3) = a
          generalize VB64.lastP3 (dchr s 3) = p; generalize VB64.lastP2 (dchr s 2) (dchr s 3) = q
          generalize s₀.r rdi = d
          bv_decide

/-! ## The epilogue -/

def maskOf (v : V) : Nat := (List.finRange 16).foldr (fun i acc => (if v i = 0 then 1 else 0) + 2 * acc) 0

theorem step_pmovmskb (s : State) (d : Reg) (r : X) : step (.pmovmskb d r) s =
    s.setR d (BitVec.ofNat 64 ((List.finRange 16).foldr (fun i acc => (if (s.x r i).msb then 1 else 0) + 2 * acc) 0)) :=
  rfl

def finMask : List Instr := [pxor 5 5, pcmpeqb 5 6, pmovmskb rax 5]
def finRest : List Instr := [movi rcx 0xFFFF, xor rax rcx, movi rcx 0, sub rcx rax, or rcx rax, sari rcx 63,
  mov rax rdi, sub rax r8, sub rax r9, or rax rcx]
theorem decodeFinal_split : decodeFinal = finMask ++ finRest := rfl

theorem finMask_rax (s : State) : (isa.runBlock finMask s).r rax = BitVec.ofNat 64 (maskOf (s.x 6)) := by
  simp only [finMask]; vsimp; simp only [step_pmovmskb, setR_r, if_true]
  simp (config := {decide := true}) only [setX_x, if_true, if_false, maskOf]
  congr 2; funext i acc; congr 1
  simp only [lane_apply, BitVec.xor_self]
  by_cases h : s.x 6 i = 0
  · rw [h]; decide
  · rw [if_neg (show ¬(0#8 = s.x 6 i) from fun e => h e.symm), if_neg h]; decide
theorem finMask_r (s : State) (r : Reg) (hr : r ∉ [rax]) : (isa.runBlock finMask s).r r = s.r r :=
  r_block _ (by decide) s r hr

theorem final_rax (s : State) : (isa.runBlock decodeFinal s).r rax =
    (s.r rdi - s.r r8 - s.r r9) |||
      ((0 - (BitVec.ofNat 64 (maskOf (s.x 6)) ^^^ 0xFFFF)) ||| (BitVec.ofNat 64 (maskOf (s.x 6)) ^^^ 0xFFFF)).sshiftRight 63 := by
  rw [decodeFinal_split, Isa.runBlock_append]
  have h0 := finMask_rax s
  have hr := finMask_r s
  generalize isa.runBlock finMask s = t at h0 hr
  simp only [finRest]; rsimp
  simp (config := {decide := true}) only [rax, rcx, rdi, r8, r9, if_true, if_false]
  rw [show t.r 7 = s.r 7 from hr rdi (by decide), show t.r 8 = s.r 8 from hr r8 (by decide),
    show t.r 9 = s.r 9 from hr r9 (by decide), show t.r 0 = _ from h0]

theorem final_mem (s : State) : (isa.runBlock decodeFinal s).mem = s.mem := mem_block (by decide) s

theorem foldr_mask (v : V) : ∀ l : List (Fin 16),
    l.foldr (fun i acc => (if v i = 0 then 1 else 0) + 2 * acc) 0 < 2 ^ l.length ∧
    (l.foldr (fun i acc => (if v i = 0 then 1 else 0) + 2 * acc) 0 = 2 ^ l.length - 1 ↔ ∀ i ∈ l, v i = 0)
  | [] => by simp
  | i :: l => by
    obtain ⟨h1, h2⟩ := foldr_mask v l
    simp only [List.foldr_cons, List.length_cons, Nat.pow_succ, List.mem_cons, forall_eq_or_imp]
    generalize l.foldr (fun i acc => (if v i = 0 then 1 else 0) + 2 * acc) 0 = F at h1 h2
    generalize 2 ^ l.length = P at h1 h2
    by_cases hv : v i = 0
    · simp only [hv, if_true, true_and]; rw [← h2]; constructor <;> omega
    · simp only [hv, if_false, false_and, iff_false]; constructor <;> omega

theorem maskOf_full (v : V) : (BitVec.ofNat 64 (maskOf v) ^^^ 0xFFFF = 0) ↔ ∀ i, v i = 0 := by
  obtain ⟨h1, h2⟩ := foldr_mask v (List.finRange 16)
  simp only [List.length_finRange] at h1 h2
  have e : (BitVec.ofNat 64 (maskOf v) ^^^ 0xFFFF = 0) ↔ BitVec.ofNat 64 (maskOf v) = 0xFFFF := by
    generalize BitVec.ofNat 64 (maskOf v) = x
    constructor <;> intro h <;> bv_decide
  rw [e, maskOf]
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

theorem errmask0 (x : BitVec 64) : ((0 - x) ||| x).sshiftRight 63 = if x = 0 then 0 else BitVec.allOnes 64 := by
  by_cases h : x = 0
  · subst h; decide
  · rw [if_neg h]; bv_decide

theorem final_ok {pad : Bool} {s₀ s : State} (h : FinalPre pad s₀ s) :
    ∃ W : List Byte, W.length ≤ decCap pad (s₀.r rdx).toNat ∧
      (isa.runBlock decodeFinal s).mem = s₀.mem.write (s₀.r rdi) W ∧
      match dec pad (dinp s₀) with
      | some out => out <+: W ∧ (isa.runBlock decodeFinal s).r rax = BitVec.ofNat 64 out.length
      | none => (isa.runBlock decodeFinal s).r rax = BitVec.allOnes 64 := by
  obtain ⟨W, hl, hm, h8, hd⟩ := h
  refine ⟨W, hl, by rw [final_mem, hm], ?_⟩
  have key : (BitVec.ofNat 64 (maskOf (s.x 6)) ^^^ 0xFFFF = 0) ↔ ¬errOf s := by
    rw [maskOf_full]; unfold errOf
    constructor
    · rintro h ⟨i, hi⟩; exact hi (h i)
    · intro h i; exact Classical.byContradiction fun hi => h ⟨i, hi⟩
  revert hd
  cases dec pad (dinp s₀) with
  | none =>
    intro he
    rw [final_rax, errmask0, if_neg (fun z => (key.mp z) he)]
    bv_decide
  | some out =>
    rintro ⟨hp, hn, hx⟩
    refine ⟨hp, ?_⟩
    rw [final_rax, errmask0, if_pos (key.mpr hn), hx]
    simp

/-! ## The whole functions -/

theorem dec_scalar_part {s₀ : State} (hp : DecPre true s₀) (s : State) (h : ∃ j W, DecInv 4 s₀ j W s) :
    isa.Terminates decScalarPart s (FinalPre true s₀) := by
  have hn := (s₀.r rdx).isLt
  obtain ⟨j, W, hI⟩ := h
  apply Isa.seq_rule (fun s => ∃ j W, DecInv 4 s₀ j W s ∧ (s₀.r rdx).toNat - j < 8)
  · refine (Isa.while_rule (M := isa) (fun k s => ∃ W, DecInv 4 s₀ (j + 4 * k) W s) ((s₀.r rdx).toNat + 1) ?_ ?_ 0 s
      ⟨W, by simpa using hI⟩).mono ?_
    · rintro k s ⟨W, hI⟩ ht
      rw [test_geu (by omega) (by omega) hI.dx] at ht; simp at ht; have := hI.le; omega
    · rintro k s ⟨W, hI⟩ ht
      rw [test_geu (by omega) (by omega) hI.dx] at ht; simp at ht
      apply Isa.block_rule
      have := scalar_advance hp hI (by have := hI.le; omega) (dscalar_step s)
      rw [show j + 4 * k + 4 = j + 4 * (k + 1) by omega] at this
      exact ⟨_, this⟩
    · rintro s ⟨k, ⟨W, hk⟩, ht⟩
      refine ⟨_, _, hk, ?_⟩
      rw [test_geu (by omega) (by have := hk.le; omega) hk.dx] at ht; simp at ht; exact ht
  · rintro s ⟨j, W, hI, hlt⟩
    apply Isa.block_rule
    have := hI.le; have := hI.mod4; have := hI.n4 (by decide)
    exact last_finish hp hI (by omega) (dlast_step s)

theorem setup_facts (s₀ : State) :
    (isa.runBlock decSetup s₀).r rdx = s₀.r rdx ∧ (isa.runBlock decSetup s₀).r rdi = s₀.r rdi ∧
    (isa.runBlock decSetup s₀).r rsi = s₀.r rsi ∧ (isa.runBlock decSetup s₀).r r8 = s₀.r rdi ∧
    (isa.runBlock decSetup s₀).r r9 = 0 ∧ (isa.runBlock decSetup s₀).x 6 = (fun _ => 0) ∧
    (isa.runBlock decSetup s₀).mem = s₀.mem := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (simp only [decSetup]; rsimp) <;>
    simp [rdx, rdi, rsi, r8, r9] <;> first | rfl | (funext i; simp [lane])

theorem not_errOf_zero {s : State} (h : s.x 6 = fun _ => 0) : ¬errOf s := by
  unfold errOf; rw [h]; simp

theorem dec_init {r : Nat} {s₀ s : State} (h4 : r ≤ (s₀.r rdx).toNat) (hn4 : r ≠ 0 → (s₀.r rdx).toNat % 4 = 0) (e2 : s.r rdx = s₀.r rdx) (e7 : s.r rdi = s₀.r rdi)
    (e6 : s.r rsi = s₀.r rsi) (e8 : s.r r8 = s₀.r rdi) (ex : s.x 6 = fun _ => 0) (em : s.mem = s₀.mem) :
    DecInv r s₀ 0 [] s := by
  refine ⟨rfl, by omega, hn4, ?_, ?_, ?_, e8, rfl, ?_, ?_, ?_⟩
  · rw [e7, show (0 / 4 * 3 : Nat) = 0 from rfl, add_ofNat_zero]
  · rw [e6, add_ofNat_zero]
  · rw [e2]; simp
  · rw [em, Mem.write_nil]
  · intro _; simp [VB64.decodeBody]
  · simp [not_errOf_zero ex]

theorem decodeWith_correct (main : P) (s₀ : State) (hp : DecPre true s₀)
    (hmain : ∀ s, DecInv 4 s₀ 0 [] s → isa.Terminates main s (FinalPre true s₀)) :
    isa.Terminates (decodeWith main) s₀ (fun s' =>
      ∃ W : List Byte, W.length ≤ decCap true (s₀.r rdx).toNat ∧ s'.mem = s₀.mem.write (s₀.r rdi) W ∧
        match VB64.decode (s₀.mem.read (s₀.r rsi) (s₀.r rdx).toNat) with
        | some out => out <+: W ∧ s'.r rax = BitVec.ofNat 64 out.length
        | none => s'.r rax = BitVec.allOnes 64) := by
  have hn := (s₀.r rdx).isLt
  have hx2 : s₀.r rdx = BitVec.ofNat 64 (s₀.r rdx).toNat := by simp
  apply Isa.seq_rule (FinalPre true s₀) _ (fun s h => Isa.block_rule (final_ok h))
  obtain ⟨e2, e7, e6, e8, e9, ex, em⟩ := setup_facts s₀
  apply Isa.seq_rule (fun s => s = isa.runBlock decSetup s₀) (Isa.block_rule rfl)
  rintro s rfl
  generalize isa.runBlock decSetup s₀ = s at *
  have sx2 : s.r rdx = BitVec.ofNat 64 (s₀.r rdx).toNat := by rw [e2]; exact hx2
  apply Isa.ite_rule
  · intro ha
    rw [test_aligned4 hn sx2] at ha; simp at ha
    apply Isa.ite_rule
    · intro hz
      rw [test_eqi (by omega) hn sx2] at hz; simp at hz
      apply Isa.block_rule
      refine ⟨[], by simp, by simp [Isa.runBlock, em, Mem.write_nil], by simp [Isa.runBlock, e8], ?_⟩
      have hi : dinp s₀ = [] := by simp [dinp, Mem.read, hz]
      rw [hi]; simp only [dec, if_true, VB64.decode, show isa.runBlock [] s = s from rfl]
      refine ⟨List.prefix_refl _, not_errOf_zero ex, ?_⟩
      simp [e7, e8, e9]
    · intro hz
      rw [test_eqi (by omega) hn sx2] at hz; simp at hz
      exact hmain s (dec_init (by omega) (fun _ => ha) e2 e7 e6 e8 ex em)
  · intro ha
    rw [test_aligned4 hn sx2] at ha; simp at ha
    apply Isa.block_rule
    have hnone : dec true (dinp s₀) = none := decode_mod _ (by simpa using ha)
    have bm : (isa.runBlock decBad s).mem = s.mem := mem_block (by decide) s
    have br : ∀ r, r ∉ [rax] → (isa.runBlock decBad s).r r = s.r r := fun r hr => r_block _ (by decide) s r hr
    have b6 : (isa.runBlock decBad s).x 6 0 = 1 := by
      simp only [decBad]; vsimp; simp [rax, ex, lane]
    refine ⟨[], by simp, by rw [bm, em, Mem.write_nil], by rw [br r8 (by decide), e8], ?_⟩
    rw [hnone]
    exact ⟨0, by rw [b6]; decide⟩

/-- Functional correctness of the scalar x86-64 decoder. Its final memory
    differs only within the destination's capacity `decCap pad n`. On valid input it
    writes the spec's decoding at dst and returns its length. On invalid
    input (`VB64.decode` gives `none`) it returns all ones (-1). -/
theorem decodeScalar_correct (s₀ : State) (hp : DecPre true s₀) :
    isa.Terminates decodeScalar s₀ (fun s' =>
      ∃ W : List Byte, W.length ≤ decCap true (s₀.r rdx).toNat ∧ s'.mem = s₀.mem.write (s₀.r rdi) W ∧
        match VB64.decode (s₀.mem.read (s₀.r rsi) (s₀.r rdx).toNat) with
        | some out => out <+: W ∧ s'.r rax = BitVec.ofNat 64 out.length
        | none => s'.r rax = BitVec.allOnes 64) :=
  decodeWith_correct _ s₀ hp (fun s h => dec_scalar_part hp s ⟨0, [], h⟩)

theorem dregs_of {s s' : State} (h : ∀ k : X, 7 ≤ k.val → s'.x k = s.x k) (hR : DRegs s) : DRegs s' :=
  { c7 := by rw [h 7 (by decide), hR.c7]
    c8 := by rw [h 8 (by decide), hR.c8]
    c9 := by rw [h 9 (by decide), hR.c9]
    c10 := by rw [h 10 (by decide), hR.c10]
    c11 := by rw [h 11 (by decide), hR.c11]
    c12 := by rw [h 12 (by decide), hR.c12]
    c13 := by rw [h 13 (by decide), hR.c13]
    c14 := by rw [h 14 (by decide), hR.c14] }

theorem decConsts_regs (s : State) : DRegs (isa.runBlock decConsts s) := by
  constructor <;> (simp only [decConsts]; vsimp) <;> simp (config := {decide := true})

theorem decInv_frame {s₀ s s' : State} {j : Nat} {W : List Byte} (hr : ∀ r, s'.r r = s.r r)
    (hm : s'.mem = s.mem) (h6 : s'.x 6 = s.x 6) {r : Nat} (hI : DecInv r s₀ j W s) : DecInv r s₀ j W s' := by
  refine ⟨hI.mod4, hI.le, hI.n4, ?_, ?_, ?_, ?_, hI.wlen, ?_, hI.wok, ?_⟩
  · rw [hr, hI.di]
  · rw [hr, hI.si]
  · rw [hr, hI.dx]
  · rw [hr, hI.d8]
  · rw [hm, hI.mem]
  · rw [← hI.err]; unfold errOf; rw [h6]

theorem dec_sse_part {s₀ : State} (hp : DecPre true s₀) (s₁ : State) (h : ∃ j W, DecInv 4 s₀ j W s₁ ∧ DRegs s₁) :
    isa.Terminates (.seq (.while (.geu rdx 20) (.block decSseBody)) decScalarPart) s₁ (FinalPre true s₀) := by
  have hn := (s₀.r rdx).isLt
  obtain ⟨j, W, h₁, hR₁⟩ := h
  apply Isa.seq_rule (fun s => ∃ j W, DecInv 4 s₀ j W s) _ (fun s h => dec_scalar_part hp s h)
  refine (Isa.while_rule (M := isa) (fun k t => (∃ W, DecInv 4 s₀ (j + 16 * k) W t) ∧ DRegs t) ((s₀.r rdx).toNat + 1)
    ?_ ?_ 0 s₁ ⟨⟨W, by simpa using h₁⟩, hR₁⟩).mono ?_
  · rintro k s ⟨⟨W, hI⟩, -⟩ ht
    rw [test_geu (by omega) (by omega) hI.dx] at ht; simp at ht; have := hI.le; omega
  · rintro k s ⟨⟨W, hI⟩, hR⟩ ht
    rw [test_geu (by omega) (by omega) hI.dx] at ht; simp at ht
    apply Isa.block_rule
    have hS := dsse_step s hR
    obtain ⟨W', hI'⟩ := sse_advance hp hI (by have := hI.le; omega) hS
    rw [show j + 16 * k + 16 = j + 16 * (k + 1) by omega] at hI'
    exact ⟨⟨W', hI'⟩, dregs_of hS.xk hR⟩
  · rintro s ⟨k, ⟨⟨W, hk⟩, -⟩, -⟩; exact ⟨_, _, hk⟩

/-- Functional correctness of the SSSE3 x86-64 decoder, with the same
    guarantees as `decodeScalar_correct`. -/
theorem decodeSsse3_correct (s₀ : State) (hp : DecPre true s₀) :
    isa.Terminates decodeSsse3 s₀ (fun s' =>
      ∃ W : List Byte, W.length ≤ decCap true (s₀.r rdx).toNat ∧ s'.mem = s₀.mem.write (s₀.r rdi) W ∧
        match VB64.decode (s₀.mem.read (s₀.r rsi) (s₀.r rdx).toNat) with
        | some out => out <+: W ∧ s'.r rax = BitVec.ofNat 64 out.length
        | none => s'.r rax = BitVec.allOnes 64) := by
  apply decodeWith_correct _ s₀ hp
  intro s₁ h₁
  apply Isa.seq_rule (fun t => DecInv 4 s₀ 0 [] t ∧ DRegs t)
  · apply Isa.block_rule
    refine ⟨decInv_frame (fun r => r_block [] (by decide_alphabet) s₁ r (by simp)) (mem_block (by decide_alphabet) s₁)
      (x_block [7, 8, 9, 10, 11, 12, 13, 14] (by decide_alphabet) s₁ 6 (by decide)) h₁, decConsts_regs s₁⟩
  rintro s₂ ⟨h₂, hR₂⟩
  exact dec_sse_part hp s₂ ⟨0, [], h₂, hR₂⟩

end VB64.X86
