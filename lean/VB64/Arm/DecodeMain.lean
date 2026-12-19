import VB64.Arm.DecodeLast

/-! # AArch64 decode: the whole function -/

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

set_option linter.unusedSectionVars false

namespace VB64.Arm

variable [A : Alphabet]
open Instr

/-- Caller obligations: buffers do not wrap and the output (of capacity
    `decCap pad n`) does not overlap the input. -/
structure DecPre (pad : Bool) (s : State) : Prop where
  src : (s.x 1).toNat + (s.x 2).toNat < 2 ^ 64
  dst : (s.x 0).toNat + decCap pad (s.x 2).toNat < 2 ^ 64
  disj : (s.x 0).toNat + decCap pad (s.x 2).toNat ≤ (s.x 1).toNat ∨
         (s.x 1).toNat + (s.x 2).toNat ≤ (s.x 0).toNat

abbrev inp (s₀ : State) : List Byte := s₀.mem.read (s₀.x 1) (s₀.x 2).toNat

/-- Some lane of the NEON error accumulator has its top bit set, or x6 is nonzero. -/
def errOf (s : State) : Prop := s.x 6 ≠ 0 ∨ ∃ i : Fin 16, (s.v 25 i).msb = true

/-- `j` chars are done. The loops leave at least `r` for the final group. -/
structure DecInv (r : Nat) (s₀ : State) (j : Nat) (W : List Byte) (s : State) : Prop where
  regs : DecRegs s
  mod4 : j % 4 = 0
  le : j + r ≤ (s₀.x 2).toNat
  x0 : s.x 0 = s₀.x 0 + BitVec.ofNat 64 (j / 4 * 3)
  x1 : s.x 1 = s₀.x 1 + BitVec.ofNat 64 j
  x2 : s.x 2 = BitVec.ofNat 64 ((s₀.x 2).toNat - j)
  x3 : s.x 3 = s₀.x 0
  x12 : s.x 12 = 0
  x13 : s.x 13 = 0
  wlen : W.length = j / 4 * 3
  mem : s.mem = s₀.mem.write (s₀.x 0) W
  wok : ((inp s₀).take j).all qok = true → W = VB64.decodeBody ((inp s₀).take j)
  err : errOf s ↔ ((inp s₀).take j).all qok = false

theorem dec_read {s₀ s : State} {j c : Nat} {W : List Byte} {pad : Bool} {r : Nat} (hp : DecPre pad s₀) (hI : DecInv r s₀ j W s)
    (hc : j + c ≤ (s₀.x 2).toNat) :
    s.mem.read (s.x 1) c = ((inp s₀).drop j).take c := by
  rw [hI.mem, hI.x1, Mem.read_write_disjoint, Mem.read_sub _ _ _ _ _ hc]
  · rw [toNat_add_of_lt (by have := hp.src; omega)]; have := hp.src; omega
  · have := hp.dst; have := decCap_ge pad (s₀.x 2).toNat; rw [hI.wlen]; have := hI.mod4; omega
  · rw [toNat_add_of_lt (by have := hp.src; omega), hI.wlen]
    have := hp.disj; have := decCap_ge pad (s₀.x 2).toNat; have := hI.mod4; omega

/-! ## Frame facts for the NEON block -/

def writesVIn (ws : List Reg) (i : Instr) : Bool :=
  match writesV i with
  | some (t, k) => (List.range k).all fun j => ws.contains (rAdd t j)
  | none => true

theorem v_block_set (ws : List Reg) {is : List Instr} (h : is.all (writesVIn ws) = true) (s : State)
    (r : Reg) (hr : r ∉ ws) : (isa.runBlock is s).v r = s.v r := by
  have := isa.runBlock_preserves (fun s => fun r => if r ∈ ws then (fun _ => 0) else s.v r) (writesVIn ws)
    (fun i hi s => by
      funext r; split
      · rfl
      · rename_i hr
        apply step_v_frame; intro t k hw j hj heq
        simp only [writesVIn, hw, List.all_eq_true, List.mem_range] at hi
        have := hi j hj; rw [heq] at this; simp at this; exact hr this) is h s
  have := congrFun this r; simpa [hr] using this

def neonWs : List Reg := [0, 1, 2, 3, 4, 5, 6, 7, 25, 26, 27, 28, 29]

theorem decNeon_v (s : State) (r : Reg) (hr : r ∉ neonWs) : (isa.runBlock decNeonBody s).v r = s.v r :=
  v_block_set neonWs (by decide) s r hr

theorem decNeon_xr (s : State) (r : Reg) (hr : r ∉ [0, 1, 2]) : (isa.runBlock decNeonBody s).x r = s.x r :=
  x_block_set _ (by decide) s r hr

theorem decRegs_of_v {s s' : State} (h : ∀ r : Reg, 16 ≤ r.val → r.val ≤ 24 → s'.v r = s.v r)
    (hR : DecRegs s) : DecRegs s' :=
  { l0 := by rw [h 16 (by decide) (by decide), hR.l0]
    l1 := by rw [h 17 (by decide) (by decide), hR.l1]
    l2 := by rw [h 18 (by decide) (by decide), hR.l2]
    l3 := by rw [h 19 (by decide) (by decide), hR.l3]
    h0 := by rw [h 20 (by decide) (by decide), hR.h0]
    h1 := by rw [h 21 (by decide) (by decide), hR.h1]
    h2 := by rw [h 22 (by decide) (by decide), hR.h2]
    h3 := by rw [h 23 (by decide) (by decide), hR.h3]
    k64 := by rw [h 24 (by decide) (by decide), hR.k64] }

theorem not_neonWs (r : Reg) (h1 : 16 ≤ r.val) (h2 : r.val ≤ 24) : r ∉ neonWs := by
  intro h; simp only [neonWs, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> revert h1 h2 <;> decide

/-! ## Chunks of the input -/

theorem all_read_iff (m : Mem) (a : BitVec 64) :
    (m.read a 64).all qok = true ↔ ∀ i : Fin 16, ∀ k < 4, qok (m (a + BitVec.ofNat 64 (4 * i.val + k))) = true := by
  rw [List.all_eq_true]
  constructor
  · intro h i k hk
    have := h _ (List.getElem_mem (l := m.read a 64) (n := 4 * i.val + k) (by simp; omega))
    rwa [Mem.read_getElem] at this
  · intro h x hx
    obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hx
    rw [Mem.read_getElem]
    have hp' : p < 64 := by simpa using hp
    have := h ⟨p / 4, by omega⟩ (p % 4) (by omega)
    rwa [show 4 * (p / 4) + p % 4 = p by omega] at this

theorem exists_lt4 (P : Nat → Prop) : (∃ k, ¬(k < 4 → P k)) ↔ (¬P 0 ∨ ¬P 1 ∨ ¬P 2 ∨ ¬P 3) := by
  constructor
  · rintro ⟨k, hk⟩
    have hk' : k < 4 ∧ ¬P k := by by_cases a : k < 4 <;> by_cases b : P k <;> simp_all
    obtain ⟨hk1, hk2⟩ := hk'
    rcases k with _ | _ | _ | _ | k
    · exact Or.inl hk2
    · exact Or.inr (Or.inl hk2)
    · exact Or.inr (Or.inr (Or.inl hk2))
    · exact Or.inr (Or.inr (Or.inr hk2))
    · omega
  · rintro (h | h | h | h)
    · exact ⟨0, fun h' => h (h' (by decide))⟩
    · exact ⟨1, fun h' => h (h' (by decide))⟩
    · exact ⟨2, fun h' => h (h' (by decide))⟩
    · exact ⟨3, fun h' => h (h' (by decide))⟩

theorem ofNat_add_ofNat' (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp

theorem neon_advance {s₀ s : State} {j : Nat} {W : List Byte} {pad : Bool} {r : Nat} (hp : DecPre pad s₀) (hI : DecInv r s₀ j W s)
    (hc : j + 64 + r ≤ (s₀.x 2).toNat) :
    DecInv r s₀ (j + 64) (W ++ neonOut s.mem (s.x 1)) (isa.runBlock decNeonBody s) := by
  have hn := (s₀.x 2).isLt
  obtain ⟨h0, h1, h2⟩ := decNeon_x s
  have hrd := dec_read hp hI (c := 64) (by omega)
  have hv : ∀ r : Reg, 16 ≤ r.val → r.val ≤ 24 → (isa.runBlock decNeonBody s).v r = s.v r :=
    fun r a b => decNeon_v s r (not_neonWs r a b)
  have hlenN : (neonOut s.mem (s.x 1)).length = 48 := by simp [neonOut]
  refine ⟨decRegs_of_v hv hI.regs, by have := hI.mod4; omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h0, hI.x0, BitVec.add_assoc, show (48 : BitVec 64) = BitVec.ofNat 64 48 from rfl, ofNat_add_ofNat']; congr 2; have := hI.mod4; omega
  · rw [h1, hI.x1, BitVec.add_assoc, show (64 : BitVec 64) = BitVec.ofNat 64 64 from rfl, ofNat_add_ofNat']
  · rw [h2, hI.x2, show (64 : BitVec 64) = BitVec.ofNat 64 64 from rfl, ofNat_sub_ofNat _ _ (by omega) (by omega)]
    congr 1
  · rw [decNeon_xr s 3 (by decide), hI.x3]
  · rw [decNeon_xr s 12 (by decide), hI.x12]
  · rw [decNeon_xr s 13 (by decide), hI.x13]
  · rw [List.length_append, hI.wlen, hlenN]; have := hI.mod4; omega
  · rw [decNeon_mem s hI.regs, hI.x0, hI.mem, ← hI.wlen, Mem.write_append]
    simp [neonOut, hI.wlen]; have := hp.dst; have := decCap_ge pad (s₀.x 2).toNat; have := hI.mod4; omega
  · intro hall
    rw [all_take_add, Bool.and_eq_true] at hall
    rw [take_add_chunk, decodeBody_append _ _ (by simp; have := hI.mod4; omega), ← hI.wok hall.1,
      ← hrd, neonOut_spec _ _ (by rw [hrd]; exact hall.2)]
  · rw [all_take_add, ← hrd, Bool.and_eq_false_iff, ← hI.err]
    have hB : (s.mem.read (s.x 1) 64).all qok = false ↔
        ∃ i : Fin 16, (qok (mc s (4 * i.val)) = false ∨ qok (mc s (4 * i.val + 1)) = false ∨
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
    rw [decNeon_xr s 6 (by decide)]
    simp only [decNeon_v25 s hI.regs, Bool.or_eq_true, Bool.not_eq_true']
    constructor
    · rintro (h | ⟨i, (((h | h) | h) | h) | h⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨i, h⟩)
      all_goals exact Or.inr ⟨i, by simp [h]⟩
    · rintro ((h | ⟨i, h⟩) | ⟨i, h | h | h | h⟩)
      · exact Or.inl h
      all_goals exact Or.inr ⟨i, by simp [h]⟩

theorem read4 (s : State) : s.mem.read (s.x 1) 4 = [chr s 0, chr s 1, chr s 2, chr s 3] := by
  simp [Mem.read, List.ofFn_succ, chr]

theorem clsErr_zero_iff (c : Byte) : clsErr c = 0 ↔ qok c = true := by
  cases h : qok c <;> simp [clsErr, h]

theorem scalar_advance {s₀ s s' : State} {j : Nat} {W : List Byte} {pad : Bool} {r : Nat} (hp : DecPre pad s₀) (hI : DecInv r s₀ j W s)
    (hc : j + 4 + r ≤ (s₀.x 2).toNat) (hS : ScalarStep s s') :
    DecInv r s₀ (j + 4) (W ++ quadBytes (chr s 0) (chr s 1) (chr s 2) (chr s 3)) s' := by
  have hn := (s₀.x 2).isLt
  have hrd := dec_read hp hI (c := 4) (by omega)
  rw [read4] at hrd
  refine ⟨decRegs_of_v (fun r _ _ => by rw [hS.v]) hI.regs, by have := hI.mod4; omega, by omega,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hS.x0, hI.x0, BitVec.add_assoc, show (3 : BitVec 64) = BitVec.ofNat 64 3 from rfl, ofNat_add_ofNat']
    congr 2; have := hI.mod4; omega
  · rw [hS.x1, hI.x1, BitVec.add_assoc, show (4 : BitVec 64) = BitVec.ofNat 64 4 from rfl, ofNat_add_ofNat']
  · rw [hS.x2, hI.x2, show (4 : BitVec 64) = BitVec.ofNat 64 4 from rfl,
      ofNat_sub_ofNat _ _ (by omega) (by omega)]
    congr 1
  · rw [hS.x 3 (by decide), hI.x3]
  · rw [hS.x 12 (by decide), hI.x12]
  · rw [hS.x 13 (by decide), hI.x13]
  · rw [List.length_append, hI.wlen, quadBytes_length]; have := hI.mod4; omega
  · rw [hS.mem, hI.x0, hI.mem, ← hI.wlen, Mem.write_append]
    simp [hI.wlen]; have := hp.dst; have := decCap_ge pad (s₀.x 2).toNat; have := hI.mod4; omega
  · intro hall
    rw [all_take_add, Bool.and_eq_true] at hall
    rw [take_add_chunk, decodeBody_append _ _ (by simp; have := hI.mod4; omega), ← hI.wok hall.1, ← hrd]
    simp [VB64.decodeBody]
  · rw [all_take_add, ← hrd, Bool.and_eq_false_iff, ← hI.err]
    unfold errOf
    rw [hS.x6, hS.v]
    simp only [List.all_cons, List.all_nil, Bool.and_true, ne_eq, or_eq_zero, clsErr_zero_iff]
    cases qok (chr s 0) <;> cases qok (chr s 1) <;> cases qok (chr s 2) <;> cases qok (chr s 3) <;>
      by_cases hx : s.x 6 = 0 <;> simp [hx]

/-! ## Finishing -/

/-- State before the epilogue: what was written, and what the epilogue needs to
    produce the right return value. -/
def FinalPre (pad : Bool) (s₀ s : State) : Prop :=
  ∃ W : List Byte, W.length ≤ decCap pad (s₀.x 2).toNat ∧ s.mem = s₀.mem.write (s₀.x 0) W ∧ s.x 3 = s₀.x 0 ∧
    match dec pad (inp s₀) with
    | some out => out <+: W ∧ ¬errOf s ∧ s.x 0 - s.x 3 + s.x 12 + s.x 13 = BitVec.ofNat 64 out.length
    | none => errOf s

theorem inp_split {s₀ : State} {j : Nat} (hj : j + 4 = (s₀.x 2).toNat) (l : List Byte)
    (hl : l = ((inp s₀).drop j).take 4) : inp s₀ = (inp s₀).take j ++ l := by
  have e : ((inp s₀).drop j).take 4 = (inp s₀).drop j := List.take_of_length_le (by simp; omega)
  rw [hl, e, List.take_append_drop]

theorem errOf_last {s s' : State} (hL : LastStep s s') :
    errOf s' ↔ errOf s ∨ lastErr (chr s 0) (chr s 1) (chr s 2) (chr s 3) ≠ 0 := by
  unfold errOf; rw [hL.x6, hL.v]
  simp only [ne_eq, or_eq_zero]
  by_cases a : s.x 6 = 0#64 <;> by_cases b : lastErr (chr s 0) (chr s 1) (chr s 2) (chr s 3) = 0#64 <;>
    by_cases c : ∃ i : Fin 16, (s.v 25 i).msb = true <;> simp [a, b, c]

theorem last_finish {s₀ s s' : State} {j : Nat} {W : List Byte} (hp : DecPre true s₀) (hI : DecInv 4 s₀ j W s)
    (hj : j + 4 = (s₀.x 2).toNat) (hL : LastStep s s') : FinalPre true s₀ s' := by
  have hn := (s₀.x 2).isLt
  have hcap : decCap true (s₀.x 2).toNat = (s₀.x 2).toNat / 4 * 3 := rfl
  have hrd := dec_read hp hI (c := 4) (by omega)
  rw [read4] at hrd
  have hsplit := inp_split hj _ hrd
  have hdec := decode_split ((inp s₀).take j) (by simp; have := hI.mod4; omega)
    (chr s 0) (chr s 1) (chr s 2) (chr s 3)
  rw [← hsplit] at hdec
  have hspec := last_spec (chr s 0) (chr s 1) (chr s 2) (chr s 3)
  have herr := errOf_last hL
  refine ⟨W ++ lastBytes (chr s 0) (chr s 1) (chr s 2) (chr s 3), ?_, ?_, ?_, ?_⟩
  · rw [List.length_append, hI.wlen, lastBytes_eq]; simp [bytesOf]; have := hI.mod4; omega
  · rw [hL.mem, hI.x0, hI.mem, ← hI.wlen, Mem.write_append]
    · rfl
    · simp [lastBytes, hI.wlen]; have := hp.dst; have := hI.mod4; omega
  · rw [hL.x3, hI.x3]
  · rw [show dec true (inp s₀) = VB64.decode (inp s₀) from rfl, hdec]
    cases hall : ((inp s₀).take j).all qok
    · simp only [if_false, Bool.false_eq_true]
      exact herr.mpr (Or.inl (hI.err.mpr hall))
    · simp only [if_true]
      have hW := hI.wok hall
      have hok : ¬errOf s := fun h => by have := hI.err.mp h; simp [hall] at this
      cases hl : decodeLast (chr s 0) (chr s 1) (chr s 2) (chr s 3) with
      | none =>
        simp only [Option.map_none]
        refine herr.mpr (Or.inr ?_)
        intro h0; have := hspec.1.mp h0; simp [hl] at this
      | some o =>
        simp only [Option.map_some]
        have h0 : lastErr (chr s 0) (chr s 1) (chr s 2) (chr s 3) = 0 := hspec.1.mpr (by simp [hl])
        obtain ⟨hpre, hlen⟩ := hspec.2 o hl
        refine ⟨?_, fun h => ?_, ?_⟩
        · rw [hW, List.prefix_append_right_inj]; exact hpre
        · rcases herr.mp h with h | h
          · exact hok h
          · exact h h0
        · rw [hL.x0, hL.x3, hL.x12, hL.x13, hI.x0, hI.x3, List.length_append, decodeBody_length,
            List.length_take, Nat.min_eq_left (by simp; omega), ← ofNat_add_ofNat', hlen]
          have e : j / 4 * 3 = j / 4 * 3 := rfl
          generalize BitVec.ofNat 64 (j / 4 * 3) = a
          generalize lastP3 (chr s 3) = p; generalize lastP2 (chr s 2) (chr s 3) = q
          generalize s₀.x 0 = d
          bv_decide

/-! ## The epilogue -/

def umaxMsb (v : V) : Byte :=
  (List.finRange 16).foldl (fun acc i => if acc < v i >>> 7 then v i >>> 7 else acc) 0

theorem final_x0 (s : State) : (isa.runBlock decodeFinal s).x 0 =
    (s.x 0 - s.x 3 + s.x 12 + s.x 13) |||
      (-(s.x 6 ||| (umaxMsb (s.v 25)).setWidth 64) ||| (s.x 6 ||| (umaxMsb (s.v 25)).setWidth 64)).sshiftRight 63 := by
  simp [decodeFinal, Isa.runBlock, isa, step, State.setX, State.setV, lane, umaxMsb]

theorem final_mem (s : State) : (isa.runBlock decodeFinal s).mem = s.mem := mem_block (by decide) s

theorem errmask (x : BitVec 64) : (-x ||| x).sshiftRight 63 = if x = 0 then 0 else BitVec.allOnes 64 := by
  by_cases h : x = 0
  · subst h; simp
  · simp only [h, if_false]; bv_decide

theorem max_step (a y : Byte) : ((if a < y then y else a) = 0) ↔ (a = 0 ∧ y = 0) := by
  split
  · rename_i h; constructor
    · intro e; bv_decide
    · intro e; bv_decide
  · rename_i h; constructor
    · intro e; bv_decide
    · intro e; exact e.1

theorem fold_max (v : V) : ∀ (l : List (Fin 16)) (acc : Byte),
    l.foldl (fun acc i => if acc < v i >>> 7 then v i >>> 7 else acc) acc = 0 ↔
      acc = 0 ∧ ∀ i ∈ l, v i >>> 7 = 0
  | [], acc => by simp
  | i :: l, acc => by
      rw [List.foldl_cons, fold_max v l, max_step]
      simp only [List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨⟨a, b⟩, c⟩; exact ⟨a, b, c⟩
      · rintro ⟨a, b, c⟩; exact ⟨⟨a, b⟩, c⟩

theorem shr7 (b : Byte) : b >>> 7 = 0#8 ↔ b.msb = false := by
  constructor <;> intro h <;> bv_decide

theorem umaxMsb_zero (v : V) : umaxMsb v = 0 ↔ ∀ i, (v i).msb = false := by
  rw [umaxMsb, fold_max]
  simp [shr7, List.mem_finRange]

theorem setWidth_zero_iff (b : Byte) : b.setWidth 64 = 0 ↔ b = 0 := by
  constructor <;> intro h <;> bv_decide

theorem final_ok {pad : Bool} {s₀ s : State} (h : FinalPre pad s₀ s) :
    ∃ W : List Byte, W.length ≤ decCap pad (s₀.x 2).toNat ∧
      (isa.runBlock decodeFinal s).mem = s₀.mem.write (s₀.x 0) W ∧
      match dec pad (inp s₀) with
      | some out => out <+: W ∧ (isa.runBlock decodeFinal s).x 0 = BitVec.ofNat 64 out.length
      | none => (isa.runBlock decodeFinal s).x 0 = BitVec.allOnes 64 := by
  obtain ⟨W, hl, hm, h3, hd⟩ := h
  refine ⟨W, hl, by rw [final_mem, hm], ?_⟩
  have key : (s.x 6 ||| (umaxMsb (s.v 25)).setWidth 64 = 0) ↔ ¬errOf s := by
    rw [or_eq_zero, setWidth_zero_iff, umaxMsb_zero]
    unfold errOf
    constructor
    · rintro ⟨a, b⟩ (c | ⟨i, c⟩)
      · exact c a
      · rw [b i] at c; exact Bool.noConfusion c
    · intro c
      refine ⟨Classical.byContradiction fun a => c (Or.inl a), fun i => ?_⟩
      cases e : (s.v 25 i).msb
      · rfl
      · exact absurd (Or.inr ⟨i, e⟩) c
  revert hd
  cases dec pad (inp s₀) with
  | none =>
    intro he
    rw [final_x0, errmask, if_neg (fun z => (key.mp z) he)]
    bv_decide
  | some out =>
    rintro ⟨hp, hn, hx⟩
    refine ⟨hp, ?_⟩
    rw [final_x0, errmask, if_pos (key.mpr hn)]
    simp [hx]

/-! ## The whole function -/

macro "dblk" : tactic => `(tactic|
  simp [Isa.runBlock, isa, step, State.setX, State.setV, State.setVs, rAdd, List.ofFn_succ,
    decSetup, decTables, loT, hiT])

theorem setup_x (s₀ : State) : (isa.runBlock decSetup s₀).x 2 = s₀.x 2 ∧
    (isa.runBlock decSetup s₀).x 0 = s₀.x 0 ∧ (isa.runBlock decSetup s₀).x 3 = s₀.x 0 ∧
    (isa.runBlock decSetup s₀).x 6 = 0 ∧ (isa.runBlock decSetup s₀).x 12 = 0 ∧
    (isa.runBlock decSetup s₀).x 13 = 0 ∧ (isa.runBlock decSetup s₀).mem = s₀.mem ∧
    (isa.runBlock decSetup s₀).v 25 = (fun _ => 0) ∧ (isa.runBlock decSetup s₀).x 1 = s₀.x 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dblk

theorem dec_setup (s₀ : State) {r : Nat} (h4 : r ≤ (s₀.x 2).toNat) :
    DecInv r s₀ 0 [] (isa.runBlock decTables (isa.runBlock decSetup s₀)) := by
  obtain ⟨e2, e0, e3, e6, e12, e13, em, e25, e1⟩ := setup_x s₀
  generalize isa.runBlock decSetup s₀ = s at *
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, rfl, by omega, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_⟩
  all_goals simp [Isa.runBlock, isa, step, State.setX, State.setV, State.setVs, rAdd, List.ofFn_succ,
    decTables, loT, hiT, e2, e0, e1, e3, e6, e12, e13, em, e25, Mem.write_nil, VB64.decodeBody, errOf]

omit A in
theorem test_aligned4 {s : State} {m : Nat} (hm : m < 2 ^ 64) (h : s.x 2 = BitVec.ofNat 64 m) :
    isa.test (.aligned4 2) s = decide (m % 4 = 0) := by
  simp only [isa, test, h]
  have : (BitVec.ofNat 64 m &&& 3#64 = 0#64) ↔ m % 4 = 0 := by
    constructor
    · intro e
      have := congrArg BitVec.toNat e
      simp [BitVec.toNat_and, Nat.mod_eq_of_lt hm] at this
      rw [show (3 : Nat) = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod] at this; exact this
    · intro e
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_and, Nat.mod_eq_of_lt hm]
      rw [show (3 : Nat) = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; exact e
  by_cases e : m % 4 = 0
  · simp [e, this.mpr e]
  · have : ¬ (BitVec.ofNat 64 m &&& 3#64 = 0#64) := fun h => e (this.mp h)
    simp [e, this]

/-- Functional correctness of `vb64_decode_neon`. Its final memory
    differs only within the destination's capacity `decCap pad n`. On valid input it
    writes the spec's decoding at dst and returns its length. On invalid
    input (`VB64.decode` gives `none`) it returns all ones (-1). -/
theorem decode_correct (s₀ : State) (hp : DecPre true s₀) :
    isa.Terminates decode s₀ (fun s' =>
      ∃ W : List Byte, W.length ≤ decCap true (s₀.x 2).toNat ∧ s'.mem = s₀.mem.write (s₀.x 0) W ∧
        match VB64.decode (s₀.mem.read (s₀.x 1) (s₀.x 2).toNat) with
        | some out => out <+: W ∧ s'.x 0 = BitVec.ofNat 64 out.length
        | none => s'.x 0 = BitVec.allOnes 64) := by
  have hn := (s₀.x 2).isLt
  have hx2 : s₀.x 2 = BitVec.ofNat 64 (s₀.x 2).toNat := by simp
  apply Isa.seq_rule (FinalPre true s₀) _ (fun s h => Isa.block_rule (final_ok h))
  obtain ⟨e2, e0, e3, e6, e12, e13, em, e25, e1⟩ := setup_x s₀
  apply Isa.seq_rule (fun s => s = isa.runBlock decSetup s₀) (Isa.block_rule rfl)
  rintro s rfl
  generalize hs : isa.runBlock decSetup s₀ = s at *
  have sx2 : s.x 2 = BitVec.ofNat 64 (s₀.x 2).toNat := by rw [e2]; exact hx2
  have notErr : ¬errOf s := by
    unfold errOf; rw [e6, e25]; simp
  apply Isa.ite_rule
  · intro ha
    rw [test_aligned4 hn sx2] at ha; simp at ha
    apply Isa.ite_rule
    · intro hz
      rw [test_eqi (by omega) hn sx2] at hz; simp at hz
      apply Isa.block_rule
      refine ⟨[], by simp, by simp [Isa.runBlock, em, Mem.write_nil], by simp [Isa.runBlock, e3], ?_⟩
      have hi : inp s₀ = [] := by simp [inp, Mem.read, hz]
      rw [hi]; simp only [dec, if_true, VB64.decode, show isa.runBlock [] s = s from rfl]
      refine ⟨List.prefix_refl _, notErr, ?_⟩
      simp [Isa.runBlock, e0, e3, e12, e13]
    · intro hz
      rw [test_eqi (by omega) hn sx2] at hz; simp at hz
      have h4 : 4 ≤ (s₀.x 2).toNat := by omega
      apply Isa.seq_rule (fun s => DecInv 4 s₀ 0 [] s)
        (Isa.block_rule (by rw [← hs]; exact dec_setup s₀ h4))
      intro s₁ h₁
      apply Isa.seq_rule (fun s => ∃ j W, DecInv 4 s₀ j W s)
      · refine (Isa.while_rule (fun k s => ∃ W, DecInv 4 s₀ (64 * k) W s) ((s₀.x 2).toNat + 1) ?_ ?_ 0 s₁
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
      · rintro s ⟨j, W, hI⟩
        apply Isa.seq_rule (fun s => ∃ j W, DecInv 4 s₀ j W s ∧ (s₀.x 2).toNat - j < 8)
        · refine (Isa.while_rule (fun k s => ∃ W, DecInv 4 s₀ (j + 4 * k) W s) ((s₀.x 2).toNat + 1) ?_ ?_ 0 s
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
        · rintro s ⟨j, W, hI, hlt⟩
          apply Isa.block_rule
          have := hI.le; have := hI.mod4
          exact last_finish hp hI (by omega) (last_step s)
  · intro ha
    rw [test_aligned4 hn sx2] at ha; simp at ha
    apply Isa.block_rule
    have hnone : dec true (inp s₀) = none := decode_mod _ (by simpa using ha)
    refine ⟨[], by simp, by simp [Isa.runBlock, isa, step, State.setX, em, Mem.write_nil],
      by simp [Isa.runBlock, isa, step, State.setX, e3], ?_⟩
    rw [hnone]
    unfold errOf; left; simp [Isa.runBlock, isa, step, State.setX]

end VB64.Arm
