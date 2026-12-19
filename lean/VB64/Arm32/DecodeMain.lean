import VB64.Arm32.DecodeLast

/-! # ARMv7 decode: the whole function -/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

set_option linter.unusedSectionVars false

namespace VB64.Arm32

variable [A : Alphabet]
open Instr

/-- Caller obligations: buffers do not wrap and the output (of capacity
    `decCap pad n`) does not overlap the input. -/
structure DecPre (pad : Bool) (s : State) : Prop where
  src : (s.r 1).toNat + (s.r 2).toNat < 2 ^ 32
  dst : (s.r 0).toNat + decCap pad (s.r 2).toNat < 2 ^ 32
  disj : (s.r 0).toNat + decCap pad (s.r 2).toNat ≤ (s.r 1).toNat ∨
         (s.r 1).toNat + (s.r 2).toNat ≤ (s.r 0).toNat

abbrev inp (s₀ : State) : List Byte := s₀.mem.read (s₀.r 1) (s₀.r 2).toNat

/-- Some lane of the error accumulator d30 has its top bit set. -/
def errOf (s : State) : Prop := ∃ i : Fin 8, (s.d 30 i).msb = true

/-- `j` chars are done. The loops leave at least `r` for the final group. -/
structure DecInv (r : Nat) (s₀ : State) (j : Nat) (W : List Byte) (s : State) : Prop where
  regs : DecRegs s
  mod4 : j % 4 = 0
  le : j + r ≤ (s₀.r 2).toNat
  r0 : s.r 0 = s₀.r 0 + BitVec.ofNat 32 (j / 4 * 3)
  r1 : s.r 1 = s₀.r 1 + BitVec.ofNat 32 j
  r2 : s.r 2 = BitVec.ofNat 32 ((s₀.r 2).toNat - j)
  r3 : s.r 3 = s₀.r 0
  wlen : W.length = j / 4 * 3
  mem : s.mem = s₀.mem.write (s₀.r 0) W
  wok : ((inp s₀).take j).all qok = true → W = VB64.decodeBody ((inp s₀).take j)
  err : errOf s ↔ ((inp s₀).take j).all qok = false

theorem dec_read {s₀ s : State} {j c : Nat} {W : List Byte} {pad : Bool} {r : Nat} (hp : DecPre pad s₀)
    (hI : DecInv r s₀ j W s)
    (hc : j + c ≤ (s₀.r 2).toNat) :
    s.mem.read (s.r 1) c = ((inp s₀).drop j).take c := by
  rw [hI.mem, hI.r1, Mem32.read_write_disjoint, Mem32.read_sub _ _ _ _ _ hc]
  · rw [toNat_add_of_lt32 (by have := hp.src; omega)]; have := hp.src; omega
  · have := hp.dst; have := decCap_ge pad (s₀.r 2).toNat; rw [hI.wlen]; have := hI.mod4; omega
  · rw [toNat_add_of_lt32 (by have := hp.src; omega), hI.wlen]
    have := hp.disj; have := decCap_ge pad (s₀.r 2).toNat; have := hI.mod4; omega

theorem all_read_iff (m : Mem32) (a : BitVec 32) :
    (m.read a 32).all qok = true ↔ ∀ i : Fin 8, ∀ k < 4, qok (m (a + BitVec.ofNat 32 (4 * i.val + k))) = true := by
  rw [List.all_eq_true]
  constructor
  · intro h i k hk
    have := h _ (List.getElem_mem (l := m.read a 32) (n := 4 * i.val + k) (by simp; omega))
    rwa [Mem32.read_getElem] at this
  · intro h x hx
    obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hx
    rw [Mem32.read_getElem]
    have hp' : p < 32 := by simpa using hp
    have := h ⟨p / 4, by omega⟩ (p % 4) (by omega)
    rwa [show 4 * (p / 4) + p % 4 = p by omega] at this

theorem all_take_add (l : List Byte) (j c : Nat) :
    (l.take (j + c)).all qok = ((l.take j).all qok && ((l.drop j).take c).all qok) := by
  rw [take_add_chunk32, List.all_append]

theorem neon_advance {s₀ s s' : State} {j : Nat} {W : List Byte} {pad : Bool} {r : Nat} (hp : DecPre pad s₀)
    (hI : DecInv r s₀ j W s) (hc : j + 32 + r ≤ (s₀.r 2).toNat) (hS : NeonStep s s') :
    DecInv r s₀ (j + 32) (W ++ neonOut s.mem (s.r 1)) s' := by
  have hn := (s₀.r 2).isLt
  have hrd := dec_read hp hI (c := 32) (by omega)
  have hlenN : (neonOut s.mem (s.r 1)).length = 24 := by simp [neonOut]
  refine ⟨decRegs_of hS.hi hI.regs, by have := hI.mod4; omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hS.r0, hI.r0, BitVec.add_assoc, show (24 : BitVec 32) = BitVec.ofNat 32 24 from rfl,
      ofNat_add_ofNat32]; congr 2; have := hI.mod4; omega
  · rw [hS.r1, hI.r1, BitVec.add_assoc, show (32 : BitVec 32) = BitVec.ofNat 32 32 from rfl, ofNat_add_ofNat32]
  · rw [hS.r2, hI.r2, show (32 : BitVec 32) = BitVec.ofNat 32 32 from rfl,
      ofNat_sub_ofNat32 _ _ (by omega) (by omega)]
    congr 1
  · rw [hS.r 3 (by decide) (by decide) (by decide), hI.r3]
  · rw [List.length_append, hI.wlen, hlenN]; have := hI.mod4; omega
  · rw [hS.mem, hI.r0, hI.mem, ← hI.wlen, Mem32.write_append]
    simp [neonOut, hI.wlen]; have := hp.dst; have := decCap_ge pad (s₀.r 2).toNat; have := hI.mod4; omega
  · intro hall
    rw [all_take_add, Bool.and_eq_true] at hall
    rw [take_add_chunk32, decodeBody_append _ _ (by simp; have := hI.mod4; omega), ← hI.wok hall.1,
      ← hrd, neonOut_spec _ _ (by rw [hrd]; exact hall.2)]
  · rw [all_take_add, ← hrd, Bool.and_eq_false_iff, ← hI.err]
    have hB : (s.mem.read (s.r 1) 32).all qok = false ↔
        ∃ i : Fin 8, (qok (mc s (4 * i.val)) = false ∨ qok (mc s (4 * i.val + 1)) = false ∨
          qok (mc s (4 * i.val + 2)) = false ∨ qok (mc s (4 * i.val + 3)) = false) := by
      rw [← Bool.not_eq_true, all_read_iff]
      constructor
      · intro h
        apply Classical.byContradiction; intro hc; apply h; intro i k hk
        have e0 : qok (mc s (4 * i.val)) = true := by
          cases hq : qok (mc s (4 * i.val)); exact absurd ⟨i, Or.inl hq⟩ hc; rfl
        have e1 : qok (mc s (4 * i.val + 1)) = true := by
          cases hq : qok (mc s (4 * i.val + 1)); exact absurd ⟨i, Or.inr (Or.inl hq)⟩ hc; rfl
        have e2 : qok (mc s (4 * i.val + 2)) = true := by
          cases hq : qok (mc s (4 * i.val + 2)); exact absurd ⟨i, Or.inr (Or.inr (Or.inl hq))⟩ hc; rfl
        have e3 : qok (mc s (4 * i.val + 3)) = true := by
          cases hq : qok (mc s (4 * i.val + 3)); exact absurd ⟨i, Or.inr (Or.inr (Or.inr hq))⟩ hc; rfl
        rcases k with _ | _ | _ | _ | k
        · exact e0
        · exact e1
        · exact e2
        · exact e3
        · omega
      · rintro ⟨i, h | h | h | h⟩ hall
        · exact Bool.noConfusion ((hall i 0 (by decide)).symm.trans h)
        · exact Bool.noConfusion ((hall i 1 (by decide)).symm.trans h)
        · exact Bool.noConfusion ((hall i 2 (by decide)).symm.trans h)
        · exact Bool.noConfusion ((hall i 3 (by decide)).symm.trans h)
    rw [hB]
    unfold errOf
    simp only [hS.err, Bool.or_eq_true, Bool.not_eq_true']
    constructor
    · rintro ⟨i, (((h | h) | h) | h) | h⟩
      · exact Or.inl ⟨i, h⟩
      all_goals exact Or.inr ⟨i, by simp [h]⟩
    · rintro (⟨i, h⟩ | ⟨i, h | h | h | h⟩)
      · exact ⟨i, by simp [h]⟩
      all_goals exact ⟨i, by simp [h]⟩

theorem read4 (s : State) : s.mem.read (s.r 1) 4 = [mc s 0, mc s 1, mc s 2, mc s 3] := by
  simp [Mem32.read, List.ofFn_succ, mc]

theorem errOf_lane {s s' : State} (hS : LaneStep s s') :
    errOf s' ↔ errOf s ∨ (qok (mc s 0) && qok (mc s 1) && qok (mc s 2) && qok (mc s 3)) = false := by
  unfold errOf
  constructor
  · rintro ⟨i, h⟩
    by_cases hi : i.val = 0
    · have : i = 0 := Fin.ext hi
      subst this
      rw [hS.err0] at h
      cases e : (s.d 30 0).msb
      · right; simp [e] at h; revert h
        cases qok (mc s 0) <;> cases qok (mc s 1) <;> cases qok (mc s 2) <;> cases qok (mc s 3) <;> simp
      · exact Or.inl ⟨0, e⟩
    · exact Or.inl ⟨i, by rw [← hS.errN i hi]; exact h⟩
  · rintro (⟨i, h⟩ | h)
    · by_cases hi : i.val = 0
      · have : i = 0 := Fin.ext hi
        subst this
        exact ⟨0, by rw [hS.err0, h]; rfl⟩
      · exact ⟨i, by rw [hS.errN i hi]; exact h⟩
    · refine ⟨0, ?_⟩
      rw [hS.err0]; revert h
      cases qok (mc s 0) <;> cases qok (mc s 1) <;> cases qok (mc s 2) <;> cases qok (mc s 3) <;> simp

theorem lane_advance {s₀ s s' : State} {j : Nat} {W : List Byte} {pad : Bool} {r : Nat} (hp : DecPre pad s₀)
    (hI : DecInv r s₀ j W s) (hc : j + 4 + r ≤ (s₀.r 2).toNat) (hS : LaneStep s s') :
    DecInv r s₀ (j + 4) (W ++ quadOut (mc s 0) (mc s 1) (mc s 2) (mc s 3)) s' := by
  have hn := (s₀.r 2).isLt
  have hrd := dec_read hp hI (c := 4) (by omega)
  rw [read4] at hrd
  refine ⟨decRegs_of hS.hi hI.regs, by have := hI.mod4; omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hS.r0, hI.r0, BitVec.add_assoc, show (3 : BitVec 32) = BitVec.ofNat 32 3 from rfl, ofNat_add_ofNat32]
    congr 2; have := hI.mod4; omega
  · rw [hS.r1, hI.r1, BitVec.add_assoc, show (4 : BitVec 32) = BitVec.ofNat 32 4 from rfl, ofNat_add_ofNat32]
  · rw [hS.r2, hI.r2, show (4 : BitVec 32) = BitVec.ofNat 32 4 from rfl,
      ofNat_sub_ofNat32 _ _ (by omega) (by omega)]
    congr 1
  · rw [hS.r 3 (by decide) (by decide) (by decide), hI.r3]
  · rw [List.length_append, hI.wlen]; simp [quadOut]; have := hI.mod4; omega
  · rw [hS.mem, hI.r0, hI.mem, ← hI.wlen, Mem32.write_append]
    simp [hI.wlen, quadOut]; have := hp.dst; have := decCap_ge pad (s₀.r 2).toNat; have := hI.mod4; omega
  · intro hall
    rw [all_take_add, Bool.and_eq_true] at hall
    rw [take_add_chunk32, decodeBody_append _ _ (by simp; have := hI.mod4; omega), ← hI.wok hall.1, ← hrd]
    have h2 := hall.2; rw [← hrd] at h2
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h2
    obtain ⟨a, b, c, d⟩ := h2
    rw [quadOut_ok _ _ _ _ a b c d]
    simp [VB64.decodeBody]
  · rw [all_take_add, ← hrd, Bool.and_eq_false_iff, ← hI.err, errOf_lane hS]
    simp [List.all_cons, Bool.and_assoc]

/-! ## Finishing -/

/-- State before the epilogue: what was written, and what the epilogue needs to
    produce the right return value. -/
def FinalPre (pad : Bool) (s₀ s : State) : Prop :=
  ∃ W : List Byte, W.length ≤ decCap pad (s₀.r 2).toNat ∧ s.mem = s₀.mem.write (s₀.r 0) W ∧ s.r 3 = s₀.r 0 ∧
    match dec pad (inp s₀) with
    | some out => out <+: W ∧ ¬errOf s ∧
        s.r 0 - s.r 3 + (s.d 16 0).signExtend 32 + (s.d 17 0).signExtend 32 = BitVec.ofNat 32 out.length
    | none => errOf s

theorem inp_split {s₀ : State} {j : Nat} (hj : j + 4 = (s₀.r 2).toNat) (l : List Byte)
    (hl : l = ((inp s₀).drop j).take 4) : inp s₀ = (inp s₀).take j ++ l := by
  have e : ((inp s₀).drop j).take 4 = (inp s₀).drop j := List.take_of_length_le (by simp; omega)
  rw [hl, e, List.take_append_drop]

theorem errOf_last {s s' : State} (hL : LastStep s s') :
    errOf s' ↔ errOf s ∨ (lastErrB (mc s 0) (mc s 1) (mc s 2) (mc s 3)).msb = true := by
  unfold errOf
  constructor
  · rintro ⟨i, h⟩
    by_cases hi : i.val = 0
    · have : i = 0 := Fin.ext hi
      subst this
      rw [hL.err0, BitVec.msb_or] at h
      cases e : (s.d 30 0).msb
      · right; simpa [e] using h
      · exact Or.inl ⟨0, e⟩
    · exact Or.inl ⟨i, by rw [← hL.errN i hi]; exact h⟩
  · rintro (⟨i, h⟩ | h)
    · by_cases hi : i.val = 0
      · have : i = 0 := Fin.ext hi
        subst this
        exact ⟨0, by rw [hL.err0, BitVec.msb_or, h]; rfl⟩
      · exact ⟨i, by rw [hL.errN i hi]; exact h⟩
    · exact ⟨0, by rw [hL.err0, BitVec.msb_or, h]; simp⟩

theorem last_finish {s₀ s s' : State} {j : Nat} {W : List Byte} (hp : DecPre true s₀)
    (hI : DecInv 4 s₀ j W s) (hj : j + 4 = (s₀.r 2).toNat) (hL : LastStep s s') : FinalPre true s₀ s' := by
  have hn := (s₀.r 2).isLt
  have hcap : decCap true (s₀.r 2).toNat = (s₀.r 2).toNat / 4 * 3 := rfl
  have hrd := dec_read hp hI (c := 4) (by omega)
  rw [read4] at hrd
  have hsplit := inp_split hj _ hrd
  have hdec := decode_split ((inp s₀).take j) (by simp; have := hI.mod4; omega)
    (mc s 0) (mc s 1) (mc s 2) (mc s 3)
  rw [← hsplit] at hdec
  have hspec := last_spec (mc s 0) (mc s 1) (mc s 2) (mc s 3)
  have herr := errOf_last hL
  refine ⟨W ++ lastOut (mc s 0) (mc s 1) (mc s 2) (mc s 3), ?_, ?_, ?_, ?_⟩
  · rw [List.length_append, hI.wlen]; simp [lastOut]; have := hI.mod4; omega
  · rw [hL.mem, hI.r0, hI.mem, ← hI.wlen, Mem32.write_append]
    simp [lastOut, hI.wlen]; have := hp.dst; have := hI.mod4; omega
  · rw [hL.r3, hI.r3]
  · rw [show dec true (inp s₀) = VB64.decode (inp s₀) from rfl, hdec]
    cases hall : ((inp s₀).take j).all qok
    · simp only [Bool.false_eq_true, ite_false]
      exact herr.mpr (Or.inl (hI.err.mpr hall))
    · simp only [ite_true]
      have hW := hI.wok hall
      have hok : ¬errOf s := fun h => by have := hI.err.mp h; simp [hall] at this
      cases hl : decodeLast (mc s 0) (mc s 1) (mc s 2) (mc s 3) with
      | none =>
        simp only [Option.map_none]
        refine herr.mpr (Or.inr ?_)
        cases h0 : (lastErrB (mc s 0) (mc s 1) (mc s 2) (mc s 3)).msb
        · have := hspec.1.mp h0; simp [hl] at this
        · rfl
      | some o =>
        simp only [Option.map_some]
        have h0 : (lastErrB (mc s 0) (mc s 1) (mc s 2) (mc s 3)).msb = false := hspec.1.mpr (by simp [hl])
        obtain ⟨hpre, hlen⟩ := hspec.2 o hl
        refine ⟨?_, fun h => ?_, ?_⟩
        · rw [hW, List.prefix_append_right_inj]; exact hpre
        · rcases herr.mp h with h | h
          · exact hok h
          · rw [h0] at h; exact Bool.noConfusion h
        · rw [hL.r0, hL.r3, hL.p3, hL.p2, hI.r0, hI.r3, List.length_append, decodeBody_length,
            List.length_take, Nat.min_eq_left (by simp; omega), ← ofNat_add_ofNat32, hlen]
          generalize BitVec.ofNat 32 (j / 4 * 3) = a
          generalize (lp3 (mc s 3)).signExtend 32 = p; generalize (lp2 (mc s 2) (mc s 3)).signExtend 32 = q
          generalize s₀.r 0 = d
          bv_decide

/-! ## The epilogue -/

def errWord (v : D) : BitVec 32 :=
  dWord (fun i => v i >>> 7) 1 ||| dWord (fun i => v i >>> 7) 0

theorem final_r0 (s : State) : (isa.runBlock decodeFinal s).r 0 =
    (s.r 0 - s.r 3 + (s.d 16 0).signExtend 32 + (s.d 17 0).signExtend 32) |||
      ((BitVec.ofNat 32 0 - errWord (s.d 30)) ||| errWord (s.d 30)).sshiftRight 31 := by
  simp [decodeFinal, Isa.runBlock, isa, step, State.setR, State.setD, errWord]

theorem final_mem (s : State) : (isa.runBlock decodeFinal s).mem = s.mem := mem_block (by decide) s

theorem errmask32 (x : BitVec 32) :
    ((BitVec.ofNat 32 0 - x) ||| x).sshiftRight 31 = if x = 0 then 0 else BitVec.allOnes 32 := by
  by_cases h : x = 0
  · subst h; simp
  · simp only [h, if_false]; bv_decide

theorem concat_or_zero (a0 a1 a2 a3 a4 a5 a6 a7 : Byte) :
    ((a7 ++ a6 ++ a5 ++ a4) ||| (a3 ++ a2 ++ a1 ++ a0) = (0 : BitVec 32)) ↔
      (a0 = 0 ∧ a1 = 0 ∧ a2 = 0 ∧ a3 = 0 ∧ a4 = 0 ∧ a5 = 0 ∧ a6 = 0 ∧ a7 = 0) := by
  constructor
  · intro h; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_decide
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl

theorem shr7 (b : Byte) : b >>> 7 = (0 : Byte) ↔ b.msb = false := by
  constructor <;> intro h <;> bv_decide

theorem errWord_zero (v : D) : errWord v = 0 ↔ ∀ i, (v i).msb = false := by
  have e : errWord v = ((v 7 >>> 7) ++ (v 6 >>> 7) ++ (v 5 >>> 7) ++ (v 4 >>> 7)) |||
      ((v 3 >>> 7) ++ (v 2 >>> 7) ++ (v 1 >>> 7) ++ (v 0 >>> 7)) := rfl
  rw [e, concat_or_zero]
  simp only [shr7]
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ ⟨i, hi⟩
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7
    · omega
  · intro h; exact ⟨h 0, h 1, h 2, h 3, h 4, h 5, h 6, h 7⟩

theorem final_ok {pad : Bool} {s₀ s : State} (h : FinalPre pad s₀ s) :
    ∃ W : List Byte, W.length ≤ decCap pad (s₀.r 2).toNat ∧
      (isa.runBlock decodeFinal s).mem = s₀.mem.write (s₀.r 0) W ∧
      match dec pad (inp s₀) with
      | some out => out <+: W ∧ (isa.runBlock decodeFinal s).r 0 = BitVec.ofNat 32 out.length
      | none => (isa.runBlock decodeFinal s).r 0 = BitVec.allOnes 32 := by
  obtain ⟨W, hl, hm, h3, hd⟩ := h
  refine ⟨W, hl, by rw [final_mem, hm], ?_⟩
  have key : errWord (s.d 30) = 0 ↔ ¬errOf s := by
    rw [errWord_zero]
    unfold errOf
    constructor
    · rintro a ⟨i, c⟩; rw [a i] at c; exact Bool.noConfusion c
    · intro c i
      cases e : (s.d 30 i).msb
      · rfl
      · exact absurd ⟨i, e⟩ c
  revert hd
  cases dec pad (inp s₀) with
  | none =>
    intro he
    rw [final_r0, errmask32, if_neg (fun z => (key.mp z) he)]
    bv_decide
  | some out =>
    rintro ⟨hp, hn, hx⟩
    refine ⟨hp, ?_⟩
    rw [final_r0, errmask32, if_pos (key.mpr hn), hx]
    simp

/-! ## The whole function -/

theorem setup_facts (s₀ : State) :
    (isa.runBlock decSetup s₀).r 2 = s₀.r 2 ∧ (isa.runBlock decSetup s₀).r 0 = s₀.r 0 ∧
    (isa.runBlock decSetup s₀).r 3 = s₀.r 0 ∧ (isa.runBlock decSetup s₀).r 1 = s₀.r 1 ∧
    (isa.runBlock decSetup s₀).mem = s₀.mem ∧ (isa.runBlock decSetup s₀).d 30 = (fun _ => 0) ∧
    (isa.runBlock decSetup s₀).d 16 = (fun _ => 0) ∧ (isa.runBlock decSetup s₀).d 17 = (fun _ => 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [Isa.runBlock, isa, step, State.setR, State.setD, decSetup]

theorem dec_setup (s₀ : State) {r : Nat} (h4 : r ≤ (s₀.r 2).toNat) :
    DecInv r s₀ 0 [] (isa.runBlock decTables (isa.runBlock decSetup s₀)) := by
  obtain ⟨e2, e0, e3, e1, em, e30, -, -⟩ := setup_facts s₀
  generalize isa.runBlock decSetup s₀ = s at *
  have hR : DecRegs (isa.runBlock decTables s) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [Isa.runBlock, isa, step, State.setD, State.setDs, dAdd, List.ofFn_succ, decTables, dT]
  have hr : (isa.runBlock decTables s).r = s.r := rs_block (by decide_alphabet) s
  have hm : (isa.runBlock decTables s).mem = s.mem := mem_block (by decide_alphabet) s
  have h30 : (isa.runBlock decTables s).d 30 = s.d 30 :=
    d_block_set [16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29] (by decide_alphabet) s 30 (by decide)
  refine ⟨hR, rfl, by omega, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · simp [hr, e0]
  · simp [hr, e1]
  · simp [hr, e2]
  · simp [hr, e3]
  · simp [hm, em, Mem32.write_nil]
  · intro _; simp [VB64.decodeBody]
  · simp [errOf, h30, e30]

theorem laneSetup_inv {s₀ s : State} {j r : Nat} {W : List Byte} (hI : DecInv r s₀ j W s) :
    DecInv r s₀ j W (isa.runBlock decLaneSetup s) ∧ LanesA (isa.runBlock decLaneSetup s) := by
  have hr : (isa.runBlock decLaneSetup s).r = s.r := rs_block (by decide) s
  have hm : (isa.runBlock decLaneSetup s).mem = s.mem := mem_block (by decide) s
  have hd : ∀ r : DReg, 4 ≤ r.val → (isa.runBlock decLaneSetup s).d r = s.d r := fun r h => by
    apply d_block_set [0, 1, 2, 3] (by decide) s r
    intro hm; simp at hm; rcases hm with rfl | rfl | rfl | rfl <;> revert h <;> decide
  refine ⟨⟨decRegs_of (fun r h _ => hd r (by omega)) hI.regs, hI.mod4, hI.le, ?_, ?_, ?_, ?_, hI.wlen, ?_,
    hI.wok, ?_⟩, ?_⟩
  · rw [hr, hI.r0]
  · rw [hr, hI.r1]
  · rw [hr, hI.r2]
  · rw [hr, hI.r3]
  · rw [hm, hI.mem]
  · unfold errOf; rw [hd 30 (by decide)]; exact hI.err
  · intro i hi
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Isa.runBlock, isa, step, State.setD, decLaneSetup]

/-- Functional correctness of `vb64_decode_armv7_neon`. It terminates; it writes
    only within the destination's capacity `decCap true n`; on valid input it writes
    the spec's decoding at dst and returns its length; on invalid input
    (`VB64.decode` gives `none`) it returns all ones (-1). -/
theorem decodeArmv7_correct (s₀ : State) (hp : DecPre true s₀) :
    isa.Terminates decode s₀ (fun s' =>
      ∃ W : List Byte, W.length ≤ decCap true (s₀.r 2).toNat ∧ s'.mem = s₀.mem.write (s₀.r 0) W ∧
        match VB64.decode (s₀.mem.read (s₀.r 1) (s₀.r 2).toNat) with
        | some out => out <+: W ∧ s'.r 0 = BitVec.ofNat 32 out.length
        | none => s'.r 0 = BitVec.allOnes 32) := by
  have hn := (s₀.r 2).isLt
  have hx2 : s₀.r 2 = BitVec.ofNat 32 (s₀.r 2).toNat := by simp
  apply Isa.seq_rule (FinalPre true s₀) _ (fun s h => Isa.block_rule (final_ok h))
  obtain ⟨e2, e0, e3, e1, em, e30, e16, e17⟩ := setup_facts s₀
  apply Isa.seq_rule (fun s => s = isa.runBlock decSetup s₀) (Isa.block_rule rfl)
  rintro s rfl
  generalize hs : isa.runBlock decSetup s₀ = s at *
  have sx2 : s.r 2 = BitVec.ofNat 32 (s₀.r 2).toNat := by rw [e2]; exact hx2
  have notErr : ¬errOf s := by
    unfold errOf; rw [e30]; simp
  apply Isa.ite_rule
  · intro ha
    rw [test_aligned4 hn sx2] at ha; simp at ha
    apply Isa.ite_rule
    · intro hz
      rw [test_eqi (by omega) hn sx2] at hz; simp at hz
      apply Isa.block_rule
      refine ⟨[], by simp, by simp [Isa.runBlock, em, Mem32.write_nil], by simp [Isa.runBlock, e3], ?_⟩
      have hi : inp s₀ = [] := by simp [inp, Mem32.read, hz]
      rw [hi]; simp only [dec, ite_true, VB64.decode, show isa.runBlock [] s = s from rfl]
      refine ⟨List.prefix_refl _, notErr, ?_⟩
      simp [e0, e3, e16, e17]
    · intro hz
      rw [test_eqi (by omega) hn sx2] at hz; simp at hz
      have h4 : 4 ≤ (s₀.r 2).toNat := by omega
      apply Isa.seq_rule (fun s => DecInv 4 s₀ 0 [] s)
        (Isa.block_rule (by rw [← hs]; exact dec_setup s₀ h4))
      intro s₁ h₁
      apply Isa.seq_rule (fun s => ∃ j W, DecInv 4 s₀ j W s)
      · refine (Isa.while_rule (fun k s => ∃ W, DecInv 4 s₀ (32 * k) W s) ((s₀.r 2).toNat + 1) ?_ ?_ 0 s₁
          ⟨[], by simpa using h₁⟩).mono ?_
        · rintro k s ⟨W, hI⟩ ht
          rw [test_geu (by omega) (by omega) hI.r2] at ht; simp at ht; have := hI.le; omega
        · rintro k s ⟨W, hI⟩ ht
          rw [test_geu (by omega) (by omega) hI.r2] at ht; simp at ht
          apply Isa.block_rule
          have := neon_advance hp hI (by have := hI.le; omega) (neon_dstep s hI.regs)
          rw [show 32 * k + 32 = 32 * (k + 1) by omega] at this
          exact ⟨_, this⟩
        · rintro s ⟨k, ⟨W, hk⟩, _⟩; exact ⟨_, _, hk⟩
      · rintro s ⟨j, W, hI⟩
        apply Isa.seq_rule (fun s => DecInv 4 s₀ j W s ∧ LanesA s) (Isa.block_rule (laneSetup_inv hI))
        rintro s ⟨hI, hA⟩
        apply Isa.seq_rule (fun s => ∃ j W, (DecInv 4 s₀ j W s ∧ LanesA s) ∧ (s₀.r 2).toNat - j < 8)
        · refine (Isa.while_rule (fun k s => ∃ W, DecInv 4 s₀ (j + 4 * k) W s ∧ LanesA s)
            ((s₀.r 2).toNat + 1) ?_ ?_ 0 s ⟨W, by simpa using hI, hA⟩).mono ?_
          · rintro k s ⟨W, hI, -⟩ ht
            rw [test_geu (by omega) (by omega) hI.r2] at ht; simp at ht; have := hI.le; omega
          · rintro k s ⟨W, hI, hA⟩ ht
            rw [test_geu (by omega) (by omega) hI.r2] at ht; simp at ht
            apply Isa.block_rule
            have hS := lane_dstep s hI.regs hA
            have := lane_advance hp hI (by have := hI.le; omega) hS
            rw [show j + 4 * k + 4 = j + 4 * (k + 1) by omega] at this
            exact ⟨_, this, hS.lanes⟩
          · rintro s ⟨k, ⟨W, hk, hA⟩, ht⟩
            refine ⟨_, _, ⟨hk, hA⟩, ?_⟩
            rw [test_geu (by omega) (by have := hk.le; omega) hk.r2] at ht; simp at ht; exact ht
        · rintro s ⟨j, W, ⟨hI, hA⟩, hlt⟩
          apply Isa.block_rule
          have := hI.le; have := hI.mod4
          exact last_finish hp hI (by omega) (last_dstep s hI.regs hA)
  · intro ha
    rw [test_aligned4 hn sx2] at ha; simp at ha
    apply Isa.block_rule
    have hnone : dec true (inp s₀) = none := decode_mod _ (by simpa using ha)
    refine ⟨[], by simp, by simp [Isa.runBlock, isa, step, State.setD, em, Mem32.write_nil],
      by simp [Isa.runBlock, isa, step, State.setD, e3], ?_⟩
    rw [hnone]
    exact ⟨0, by simp [Isa.runBlock, isa, step, State.setD]; decide⟩

end VB64.Arm32
