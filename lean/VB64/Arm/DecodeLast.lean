import VB64.Arm.DecodeProof

/-! # AArch64 decode: the final quad -/

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace VB64.Arm
open Instr

theorem step_bic (s : State) (d n m : Reg) : step (.bic d n m) s = s.setX d (s.x n &&& ~~~(s.x m)) := rfl
theorem step_orn (s : State) (d n m : Reg) : step (.orn d n m) s = s.setX d (s.x n ||| ~~~(s.x m)) := rfl
theorem step_orr (s : State) (d n m : Reg) : step (.orr d n m) s = s.setX d (s.x n ||| s.x m) := rfl
theorem step_and (s : State) (d n m : Reg) : step (.and d n m) s = s.setX d (s.x n &&& s.x m) := rfl
theorem step_lsli (s : State) (d n : Reg) (sh : Nat) : step (.lsli d n sh) s = s.setX d (s.x n <<< sh) := rfl
theorem step_movz (s : State) (d : Reg) (k : Nat) : step (.movz d k) s = s.setX d (BitVec.ofNat 64 k) := rfl
theorem step_andm (s : State) (d n : Reg) (k : Nat) :
    step (.andm d n k) s = s.setX d (s.x n &&& BitVec.ofNat 64 (2 ^ k - 1)) := rfl

macro "xsimp" : tactic => `(tactic|
  simp only [Isa.runBlock, isa_step, List.cons_append, List.nil_append, step_bic, step_orn, step_orr,
    step_and, step_lsli, step_movz, step_andm, step_addi, step_subi, step_lsri, setX_x_self, setX_mem, setX_v])

theorem ne_of_dec {a b : Reg} (h : (a == b) = false := by decide) : a ≠ b := by simpa using h

/-! ## Pad detection -/

def padMask (c : Byte) : BitVec 64 := if c = padChar then BitVec.allOnes 64 else 0

set_option maxRecDepth 100000 in
theorem notPad_11 (s : State) (c : Byte) (h5 : s.x 5 = c.setWidth 64) :
    (isa.runBlock notPad s).x 11 = ~~~(padMask c) := by
  simp [notPad, Isa.runBlock, isa, step, State.setX, h5, padMask]
  clear h5; revert c; decide

def padBlock (k : Nat) : List Instr := [ldrb 5 1 k] ++ notPad

theorem padBlock_11 (s : State) (k : Nat) : (isa.runBlock (padBlock k) s).x 11 = ~~~(padMask (chr s k)) := by
  simp only [padBlock, Isa.runBlock_append]
  exact notPad_11 _ _ (by simp [Isa.runBlock, isa, step, State.setX])

theorem padBlock_x (s : State) (k : Nat) (r : Reg) (hr : r ∉ [5, 9, 10, 11]) :
    (isa.runBlock (padBlock k) s).x r = s.x r :=
  x_block_set _ (by simp [padBlock, notPad, writesIn, writesX]) s r hr
theorem padBlock_mem (s : State) (k : Nat) : (isa.runBlock (padBlock k) s).mem = s.mem :=
  mem_block (by simp [padBlock, notPad, noStore]) s
theorem padBlock_v (s : State) (k : Nat) : (isa.runBlock (padBlock k) s).v = s.v :=
  v_block (by simp [padBlock, notPad, noV, writesV]) s

/-! ## Accumulating a char -/

theorem accChar_spec (t : State) :
    (isa.runBlock accChar t).x 17 = t.x 17 <<< 6 ||| t.x 7 ∧
    (isa.runBlock accChar t).x 6 = t.x 6 ||| t.x 8 ∧
    (∀ r : Reg, r ≠ 6 → r ≠ 17 → (isa.runBlock accChar t).x r = t.x r) ∧
    (isa.runBlock accChar t).mem = t.mem ∧ (isa.runBlock accChar t).v = t.v := by
  refine ⟨?_, ?_, ?_, mem_block (by decide) t, v_block (by decide) t⟩
  · simp only [accChar]; xsimp; simp only [setX_x_ne _ _ (ne_of_dec : (7 : Reg) ≠ 17), setX_x_ne _ _ (ne_of_dec : (7 : Reg) ≠ 6),
      setX_x_ne _ _ (ne_of_dec : (17 : Reg) ≠ 6)]
  · simp only [accChar]; xsimp; simp only [setX_x_ne _ _ (ne_of_dec : (6 : Reg) ≠ 17), setX_x_self]
  · intro r h6 h17; simp only [accChar]; xsimp; simp only [setX_x_ne _ _ h6, setX_x_ne _ _ h17]

/-- What a `decChar k fix` does, given what `fix` does to x7/x8 and which registers it writes. -/
theorem decChar_fix (s : State) (k : Nat) (fix : List Instr) (ws : List Reg)
    (hw : fix.all (writesIn ws) = true) (h17w : (17 : Reg) ∉ ws) (h6w : (6 : Reg) ∉ ws) (hns : fix.all noStore = true) (hnv : fix.all noV = true)
    (f7 f8 : State → BitVec 64)
    (h7 : ∀ t, (isa.runBlock fix t).x 7 = f7 t) (h8 : ∀ t, (isa.runBlock fix t).x 8 = f8 t) :
    let t := isa.runBlock (clsBlock k) s
    let s' := isa.runBlock (decChar k fix) s
    t.x 7 = (qval (chr s k)).setWidth 64 ∧ t.x 8 = clsErr (chr s k) ∧
    (∀ r : Reg, r ∉ [5, 7, 8, 9, 10, 11] → t.x r = s.x r) ∧
    s'.x 17 = s.x 17 <<< 6 ||| f7 t ∧ s'.x 6 = s.x 6 ||| f8 t ∧
    (∀ r : Reg, r ≠ 6 → r ≠ 17 → s'.x r = (isa.runBlock fix t).x r) ∧
    s'.mem = s.mem ∧ s'.v = s.v := by
  intro t s'
  obtain ⟨c7, c8⟩ := clsBlock_spec s k
  have cx := clsBlock_x s k
  have hs' : s' = isa.runBlock accChar (isa.runBlock fix t) := by
    simp only [s', t, decChar_eq]; rw [Isa.runBlock_append, Isa.runBlock_append]
  obtain ⟨a17, a6, ax, am, av⟩ := accChar_spec (isa.runBlock fix t)
  have fx : ∀ r ∉ ws, (isa.runBlock fix t).x r = t.x r := fun r hr => x_block_set ws hw t r hr
  refine ⟨c7, c8, cx, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs', a17, h7, fx 17 h17w, cx 17 (by decide)]
  · rw [hs', a6, h8, fx 6 h6w, cx 6 (by decide)]
  · intro r h6 h17; rw [hs', ax r h6 h17]
  · rw [hs', am, mem_block hns, clsBlock_mem]
  · rw [hs', av, v_block hnv, clsBlock_v]

/-! ## The whole final quad -/

def fix1 : List Instr := [addi 14 7 0]
def fix2 : List Instr := [bic 8 8 13, bic 7 7 13, addi 15 7 0]
def fix3 : List Instr := [bic 8 8 12, bic 7 7 12]
def lastChk : List Instr := [andm 9 14 4, and 9 9 13, orr 6 6 9, andm 9 15 2, and 9 9 12, orr 6 6 9]
def lastTail : List Instr := storeGroup ++ [addi 0 0 3]
def padA : List Instr := [movz 12 0, orn 12 12 11]
def padB : List Instr := [bic 13 12 11]

theorem decLast_eq : decLast =
    padBlock 3 ++ padA ++ padBlock 2 ++ padB ++ [movz 17 0] ++ decChar 0 ++ decChar 1 fix1 ++
      decChar 2 fix2 ++ decChar 3 fix3 ++ lastChk ++ lastTail := by
  simp [decLast, padBlock, padA, padB, fix1, fix2, fix3, lastChk, lastTail]

theorem lastTail_mem (t : State) : (isa.runBlock lastTail t).mem =
    t.mem.write (t.x 0) (leBytes (t.x 17 >>> 16) 1 ++ leBytes (t.x 17 >>> 8) 1 ++ leBytes (t.x 17) 1) := by
  simp only [lastTail, storeGroup, Isa.runBlock, List.cons_append, List.nil_append, step_strb_mem,
    step_strb_x, isa_step, setX_mem, step_lsri, step_addi, setX_x_self,
    setX_x_ne _ _ (by decide : (17 : Reg) ≠ 9), setX_x_ne _ _ (by decide : (0 : Reg) ≠ 9),
    show t.x 0 + BitVec.ofNat 64 0 = t.x 0 by simp]
  rw [write3 _ _ _ _ _ (by simp) (by simp) (by simp)]

/-- The final quad's outcome, as functions of its four chars. -/
def lastP3 (c3 : Byte) : BitVec 64 := padMask c3
def lastP2 (c2 c3 : Byte) : BitVec 64 := padMask c3 &&& padMask c2
def lastM2 (c2 c3 : Byte) : BitVec 64 := (qval c2).setWidth 64 &&& ~~~(lastP2 c2 c3)
def lastM3 (c3 : Byte) : BitVec 64 := (qval c3).setWidth 64 &&& ~~~(lastP3 c3)
def lastGroup (c0 c1 c2 c3 : Byte) : BitVec 64 :=
  (((((0 : BitVec 64) <<< 6 ||| (qval c0).setWidth 64) <<< 6 ||| (qval c1).setWidth 64) <<< 6 |||
    lastM2 c2 c3) <<< 6) ||| lastM3 c3
def lastErr (c0 c1 c2 c3 : Byte) : BitVec 64 :=
  clsErr c0 ||| clsErr c1 ||| (clsErr c2 &&& ~~~(lastP2 c2 c3)) ||| (clsErr c3 &&& ~~~(lastP3 c3)) |||
    ((qval c1).setWidth 64 &&& 15 &&& lastP2 c2 c3) ||| (lastM2 c2 c3 &&& 3 &&& lastP3 c3)

structure LastStep (s s' : State) : Prop where
  mem : s'.mem = s.mem.write (s.x 0) (leBytes (lastGroup (chr s 0) (chr s 1) (chr s 2) (chr s 3) >>> 16) 1 ++
    leBytes (lastGroup (chr s 0) (chr s 1) (chr s 2) (chr s 3) >>> 8) 1 ++
    leBytes (lastGroup (chr s 0) (chr s 1) (chr s 2) (chr s 3)) 1)
  x6 : s'.x 6 = s.x 6 ||| lastErr (chr s 0) (chr s 1) (chr s 2) (chr s 3)
  x12 : s'.x 12 = lastP3 (chr s 3)
  x13 : s'.x 13 = lastP2 (chr s 2) (chr s 3)
  x0 : s'.x 0 = s.x 0 + 3
  x3 : s'.x 3 = s.x 3
  v : s'.v = s.v

theorem fix1_spec (t : State) : (isa.runBlock fix1 t).x 7 = t.x 7 ∧ (isa.runBlock fix1 t).x 8 = t.x 8 ∧
    (isa.runBlock fix1 t).x 14 = t.x 7 := by
  simp only [fix1]; xsimp
  simp only [setX_x_ne _ _ (by decide : (7 : Reg) ≠ 14), setX_x_ne _ _ (by decide : (8 : Reg) ≠ 14)]
  simp

theorem fix2_spec (t : State) : (isa.runBlock fix2 t).x 7 = t.x 7 &&& ~~~(t.x 13) ∧
    (isa.runBlock fix2 t).x 8 = t.x 8 &&& ~~~(t.x 13) ∧ (isa.runBlock fix2 t).x 15 = t.x 7 &&& ~~~(t.x 13) := by
  simp only [fix2]; xsimp
  simp only [setX_x_ne _ _ (by decide : (7 : Reg) ≠ 15), setX_x_ne _ _ (by decide : (8 : Reg) ≠ 15),
    setX_x_ne _ _ (by decide : (8 : Reg) ≠ 7), setX_x_ne _ _ (by decide : (13 : Reg) ≠ 7),
    setX_x_ne _ _ (by decide : (13 : Reg) ≠ 8), setX_x_ne _ _ (by decide : (7 : Reg) ≠ 8), setX_x_self]
  simp

theorem fix3_spec (t : State) : (isa.runBlock fix3 t).x 7 = t.x 7 &&& ~~~(t.x 12) ∧
    (isa.runBlock fix3 t).x 8 = t.x 8 &&& ~~~(t.x 12) := by
  simp only [fix3]; xsimp
  simp only [setX_x_ne _ _ (by decide : (8 : Reg) ≠ 7), setX_x_ne _ _ (by decide : (12 : Reg) ≠ 7),
    setX_x_ne _ _ (by decide : (12 : Reg) ≠ 8), setX_x_ne _ _ (by decide : (7 : Reg) ≠ 8), setX_x_self]
  trivial

theorem decChar_fix_frame (s : State) (k : Nat) (fix : List Instr) (ws : List Reg)
    (hw : fix.all (writesIn ws) = true) (r : Reg) (hr : r ∉ [5, 6, 7, 8, 9, 10, 11, 17] ++ ws)
    (hx : ∀ r : Reg, r ≠ 6 → r ≠ 17 → (isa.runBlock (decChar k fix) s).x r =
      (isa.runBlock fix (isa.runBlock (clsBlock k) s)).x r) :
    (isa.runBlock (decChar k fix) s).x r = s.x r := by
  simp only [List.mem_append, not_or] at hr
  rw [hx r (fun h => hr.1 (by simp [h])) (fun h => hr.1 (by simp [h])),
    x_block_set ws hw _ r hr.2, clsBlock_x s k r (not_mem_sub (b := [5, 7, 8, 9, 10, 11]) hr.1 (by decide))]

theorem lastChk_spec (t : State) : (isa.runBlock lastChk t).x 6 =
    t.x 6 ||| (t.x 14 &&& 15 &&& t.x 13) ||| (t.x 15 &&& 3 &&& t.x 12) := by
  simp only [lastChk]; xsimp
  simp only [setX_x_ne _ _ (by decide : (6 : Reg) ≠ 9), setX_x_ne _ _ (by decide : (13 : Reg) ≠ 9),
    setX_x_ne _ _ (by decide : (12 : Reg) ≠ 9), setX_x_ne _ _ (by decide : (14 : Reg) ≠ 9),
    setX_x_ne _ _ (by decide : (15 : Reg) ≠ 9), setX_x_ne _ _ (by decide : (14 : Reg) ≠ 6),
    setX_x_ne _ _ (by decide : (15 : Reg) ≠ 6), setX_x_ne _ _ (by decide : (13 : Reg) ≠ 6),
    setX_x_ne _ _ (by decide : (12 : Reg) ≠ 6), setX_x_ne _ _ (by decide : (9 : Reg) ≠ 6), setX_x_self]
  rfl

theorem lastChk_x (t : State) (r : Reg) (hr : r ∉ [6, 9]) : (isa.runBlock lastChk t).x r = t.x r :=
  x_block_set _ (by decide) t r hr

theorem last_step (s : State) : LastStep s (isa.runBlock decLast s) := by
  rw [decLast_eq]
  repeat rw [Isa.runBlock_append]
  -- pad masks
  have a11 := padBlock_11 s 3; have ax := padBlock_x s 3; have am := padBlock_mem s 3; have av := padBlock_v s 3
  generalize isa.runBlock (padBlock 3) s = sa at a11 ax am av
  generalize hsb : isa.runBlock padA sa = sb
  have b12 : sb.x 12 = lastP3 (chr s 3) := by
    rw [← hsb]; simp only [padA]; xsimp
    simp only [setX_x_ne _ _ (by decide : (11 : Reg) ≠ 12), a11, BitVec.not_not, BitVec.zero_or, lastP3]
  have bx : ∀ r : Reg, r ≠ 12 → sb.x r = sa.x r := fun r h => by rw [← hsb]; simp only [padA]; xsimp; simp only [setX_x_ne _ _ h]
  have bm : sb.mem = sa.mem := by rw [← hsb]; rfl
  have bv : sb.v = sa.v := by rw [← hsb]; rfl
  have c11 := padBlock_11 sb 2; have cx := padBlock_x sb 2; have cm := padBlock_mem sb 2; have cv := padBlock_v sb 2
  generalize isa.runBlock (padBlock 2) sb = sc at c11 cx cm cv
  have e1 : ∀ k, chr sb k = chr s k := fun k => by
    simp only [chr, bm, am, bx 1 (by decide), ax 1 (by decide)]
  rw [e1] at c11
  generalize hsd : isa.runBlock padB sc = sd
  have d13 : sd.x 13 = lastP2 (chr s 2) (chr s 3) := by
    rw [← hsd]; simp only [padB]; xsimp
    simp only [c11, BitVec.not_not, cx 12 (by decide), b12, lastP2, lastP3]
  have dx : ∀ r : Reg, r ≠ 13 → sd.x r = sc.x r := fun r h => by rw [← hsd]; simp only [padB]; xsimp; simp only [setX_x_ne _ _ h]
  have dm : sd.mem = sc.mem := by rw [← hsd]; rfl
  have dv : sd.v = sc.v := by rw [← hsd]; rfl
  -- frame facts back to s
  have sdx : ∀ r : Reg, r ∉ [5, 9, 10, 11, 12, 13] → sd.x r = s.x r := fun r hr => by
    rw [dx r (fun h => hr (by simp [h])), cx r (not_mem_sub (b := [5, 9, 10, 11]) hr (by decide)),
      bx r (fun h => hr (by simp [h])), ax r (not_mem_sub (b := [5, 9, 10, 11]) hr (by decide))]
  have sdm : sd.mem = s.mem := by rw [dm, cm, bm, am]
  have sdv : sd.v = s.v := by rw [dv, cv, bv, av]
  have sd12 : sd.x 12 = lastP3 (chr s 3) := by rw [dx 12 (by decide), cx 12 (by decide), b12]
  have chr_sd : ∀ k, chr sd k = chr s k := fun k => by simp only [chr, sdm, sdx 1 (by decide)]
  generalize hse : isa.runBlock [movz 17 0] sd = se
  have e17 : se.x 17 = 0 := by rw [← hse]; xsimp; rfl
  have ex : ∀ r : Reg, r ≠ 17 → se.x r = sd.x r := fun r h => by rw [← hse]; xsimp; simp only [setX_x_ne _ _ h]
  have em : se.mem = sd.mem := by rw [← hse]; rfl
  have ev : se.v = sd.v := by rw [← hse]; rfl
  have chr_se : ∀ k, chr se k = chr s k := fun k => by simp only [chr, em, ex 1 (by decide), chr_sd]
  -- char 0
  have h0 := decChar_step se 0
  generalize isa.runBlock (decChar 0) se = t0 at h0
  have chr_t0 : ∀ k, chr t0 k = chr s k := fun k => by simp only [chr, h0.mem, h0.x 1 (by decide), chr_se]
  rw [chr_se] at h0
  -- char 1
  obtain ⟨v1, w1, -, g17, g6, gx', gm, gv⟩ := decChar_fix t0 1 fix1 [14] (by decide) (by decide) (by decide)
    (by decide) (by decide) (fun t => t.x 7) (fun t => t.x 8) (fun t => (fix1_spec t).1)
    (fun t => (fix1_spec t).2.1)
  have gfr := fun r hr => decChar_fix_frame t0 1 fix1 [14] (by decide) r hr gx'
  have x14 : (isa.runBlock (decChar 1 fix1) t0).x 14 = (qval (chr s 1)).setWidth 64 := by
    rw [gx' 14 (by decide) (by decide), (fix1_spec _).2.2, v1, chr_t0]

  rw [v1, chr_t0] at g17; rw [w1, chr_t0] at g6
  clear gx' v1 w1
  generalize isa.runBlock (decChar 1 fix1) t0 = t1 at g17 g6 gm gv gfr x14
  have chr_t1 : ∀ k, chr t1 k = chr s k := fun k => by simp only [chr, gm, gfr 1 (by decide), chr_t0]
  have t1_13 : t1.x 13 = lastP2 (chr s 2) (chr s 3) := by
    rw [gfr 13 (by decide), h0.x 13 (by decide), ex 13 (by decide), d13]
  have t1_12 : t1.x 12 = lastP3 (chr s 3) := by
    rw [gfr 12 (by decide), h0.x 12 (by decide), ex 12 (by decide), sd12]
  -- char 2
  obtain ⟨v2, w2, cx2, k17, k6, kx', km, kv⟩ := decChar_fix t1 2 fix2 [7, 8, 15] (by decide) (by decide)
    (by decide) (by decide) (by decide) (fun t => t.x 7 &&& ~~~(t.x 13)) (fun t => t.x 8 &&& ~~~(t.x 13))
    (fun t => (fix2_spec t).1) (fun t => (fix2_spec t).2.1)
  have kfr := fun r hr => decChar_fix_frame t1 2 fix2 [7, 8, 15] (by decide) r hr kx'
  have x15 : (isa.runBlock (decChar 2 fix2) t1).x 15 = lastM2 (chr s 2) (chr s 3) := by
    rw [kx' 15 (by decide) (by decide), (fix2_spec _).2.2, v2, cx2 13 (by decide), t1_13, chr_t1]; rfl

  rw [v2, cx2 13 (by decide), t1_13, chr_t1] at k17; rw [w2, cx2 13 (by decide), t1_13, chr_t1] at k6
  clear kx' v2 w2 cx2
  generalize isa.runBlock (decChar 2 fix2) t1 = t2 at k17 k6 km kv kfr x15
  have chr_t2 : ∀ k, chr t2 k = chr s k := fun k => by simp only [chr, km, kfr 1 (by decide), chr_t1]
  have t2_12 : t2.x 12 = lastP3 (chr s 3) := by rw [kfr 12 (by decide), t1_12]
  -- char 3
  obtain ⟨v3, w3, cx3, l17, l6, lx', lm, lv⟩ := decChar_fix t2 3 fix3 [7, 8] (by decide) (by decide)
    (by decide) (by decide) (by decide) (fun t => t.x 7 &&& ~~~(t.x 12)) (fun t => t.x 8 &&& ~~~(t.x 12))
    (fun t => (fix3_spec t).1) (fun t => (fix3_spec t).2)
  have lfr := fun r hr => decChar_fix_frame t2 3 fix3 [7, 8] (by decide) r hr lx'

  rw [v3, cx3 12 (by decide), t2_12, chr_t2] at l17; rw [w3, cx3 12 (by decide), t2_12, chr_t2] at l6
  clear lx' v3 w3 cx3
  generalize isa.runBlock (decChar 3 fix3) t2 = t3 at l17 l6 lm lv lfr
  -- final checks and store
  have q6 := lastChk_spec t3
  have qx := lastChk_x t3
  have q14 : t3.x 14 = (qval (chr s 1)).setWidth 64 := by rw [lfr 14 (by decide), kfr 14 (by decide), x14]
  have q15 : t3.x 15 = lastM2 (chr s 2) (chr s 3) := by rw [lfr 15 (by decide), x15]
  have q13 : t3.x 13 = lastP2 (chr s 2) (chr s 3) := by rw [lfr 13 (by decide), kfr 13 (by decide), t1_13]
  have q12 : t3.x 12 = lastP3 (chr s 3) := by rw [lfr 12 (by decide), t2_12]
  have q17 : t3.x 17 = lastGroup (chr s 0) (chr s 1) (chr s 2) (chr s 3) := by
    rw [l17, k17, g17, h0.x17, e17]; rfl
  have q6' : t3.x 6 = s.x 6 ||| clsErr (chr s 0) ||| clsErr (chr s 1) |||
      (clsErr (chr s 2) &&& ~~~(lastP2 (chr s 2) (chr s 3))) ||| (clsErr (chr s 3) &&& ~~~(lastP3 (chr s 3))) := by
    rw [l6, k6, g6, h0.x6, ex 6 (by decide), sdx 6 (by decide)]
  have q0 : t3.x 0 = s.x 0 := by
    rw [lfr 0 (by decide), kfr 0 (by decide), gfr 0 (by decide), h0.x 0 (by decide), ex 0 (by decide),
      sdx 0 (by decide)]
  have q3 : t3.x 3 = s.x 3 := by
    rw [lfr 3 (by decide), kfr 3 (by decide), gfr 3 (by decide), h0.x 3 (by decide), ex 3 (by decide),
      sdx 3 (by decide)]
  have qm : t3.mem = s.mem := by rw [lm, km, gm, h0.mem, em, sdm]
  have qv : t3.v = s.v := by rw [lv, kv, gv, h0.v, ev, sdv]
  generalize hu : isa.runBlock lastChk t3 = u at q6 qx
  have um : u.mem = t3.mem := by rw [← hu]; exact mem_block (by decide) t3
  have uv : u.v = t3.v := by rw [← hu]; exact v_block (by decide) t3
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [lastTail_mem, um, qm, qx 0 (by decide), q0, qx 17 (by decide), q17]
  · rw [x_block 6 (is := lastTail) (by decide) u, q6, q14, q13, q15, q12, q6']
    simp only [lastErr, BitVec.or_assoc]
  · rw [x_block 12 (is := lastTail) (by decide) u, qx 12 (by decide), q12]
  · rw [x_block 13 (is := lastTail) (by decide) u, qx 13 (by decide), q13]
  · simp only [lastTail, storeGroup, Isa.runBlock, List.cons_append, List.nil_append, step_strb_x, isa_step,
      step_lsri, step_addi, setX_x_self, setX_x_ne _ _ (by decide : (0 : Reg) ≠ 9), qx 0 (by decide), q0]; rfl
  · rw [x_block 3 (is := lastTail) (by decide) u, qx 3 (by decide), q3]
  · rw [v_block (is := lastTail) (by decide) u, uv, qv]

/-! ## The final quad against `decodeLast` -/

def lastBytes (c0 c1 c2 c3 : Byte) : List Byte :=
  leBytes (lastGroup c0 c1 c2 c3 >>> 16) 1 ++ leBytes (lastGroup c0 c1 c2 c3 >>> 8) 1 ++
    leBytes (lastGroup c0 c1 c2 c3) 1

theorem dec6_some {c : Byte} (h : qok c = true) : dec6 c = some (qval c) := by
  simp only [qok, qval] at *; cases e : dec6 c <;> simp_all
theorem dec6_none {c : Byte} (h : qok c = false) : dec6 c = none := by
  simp only [qok] at h; cases e : dec6 c <;> simp_all
theorem qok_pad : qok padChar = false := by simp [qok, dec6_pad]
theorem clsErr_ok {c : Byte} (h : qok c = true) : clsErr c = 0 := by simp [clsErr, h]
theorem clsErr_bad {c : Byte} (h : qok c = false) : clsErr c = BitVec.allOnes 64 := by simp [clsErr, h]

def m2Of (c2 c3 : Byte) : BitVec 6 := if c3 = padChar ∧ c2 = padChar then 0 else qval c2
def m3Of (c3 : Byte) : BitVec 6 := if c3 = padChar then 0 else qval c3

theorem lastM2_eq (c2 c3 : Byte) : lastM2 c2 c3 = (m2Of c2 c3).setWidth 64 := by
  unfold lastM2 lastP2 padMask m2Of
  by_cases h3 : c3 = padChar <;> by_cases h2 : c2 = padChar <;> simp [h3, h2] <;> bv_decide
theorem lastM3_eq (c3 : Byte) : lastM3 c3 = (m3Of c3).setWidth 64 := by
  unfold lastM3 lastP3 padMask m3Of
  by_cases h3 : c3 = padChar <;> simp [h3] <;> bv_decide

theorem lastBytes_eq (c0 c1 c2 c3 : Byte) :
    lastBytes c0 c1 c2 c3 = bytesOf (qval c0 ++ qval c1 ++ m2Of c2 c3 ++ m3Of c3) := by
  have := pack_quad (qval c0) (qval c1) (m2Of c2 c3) (m3Of c3)
  simp only at this
  rw [← this, lastBytes, lastGroup, lastM2_eq, lastM3_eq]

theorem low4 (v : BitVec 6) : (v.setWidth 64 &&& 15 = 0) ↔ v.extractLsb' 0 4 = 0 := by
  constructor <;> intro h <;> bv_decide
theorem low2 (v : BitVec 6) : (v.setWidth 64 &&& 3 = 0) ↔ v.extractLsb' 0 2 = 0 := by
  constructor <;> intro h <;> bv_decide

theorem or_eq_zero {a b : BitVec 64} : a ||| b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h; constructor <;> bv_decide
  · rintro ⟨rfl, rfl⟩; simp

/-- Everything the final quad's code computes agrees with `decodeLast`. -/
theorem last_spec (c0 c1 c2 c3 : Byte) :
    (lastErr c0 c1 c2 c3 = 0 ↔ (decodeLast c0 c1 c2 c3).isSome) ∧
    ∀ out, decodeLast c0 c1 c2 c3 = some out →
      out <+: lastBytes c0 c1 c2 c3 ∧
      BitVec.ofNat 64 out.length = 3 + lastP3 c3 + lastP2 c2 c3 := by
  rw [lastBytes_eq]
  by_cases h3 : c3 = padChar <;> by_cases h2 : c2 = padChar
  · -- `xy==`
    subst h3 h2
    have hm2 : m2Of padChar padChar = 0 := by simp [m2Of]
    have hm3 : m3Of padChar = 0 := by simp [m3Of]
    simp only [lastErr, lastP2, lastP3, lastM2, padMask, if_true, decodeLast, clsErr_bad qok_pad, hm2, hm3,
      BitVec.and_allOnes, BitVec.not_allOnes, BitVec.and_zero, BitVec.or_zero, Option.bind_eq_bind]
    cases q0 : qok c0 <;> cases q1 : qok c1 <;>
      simp only [clsErr_ok, clsErr_bad, q0, q1, dec6_some, dec6_none, Option.bind_none, Option.bind_some,
        Option.isSome_none, BitVec.zero_or]
    · refine ⟨?_, fun out h => by cases h⟩
      simp only [Bool.false_eq_true, iff_false]; bv_decide
    · refine ⟨?_, fun out h => by cases h⟩
      simp only [Bool.false_eq_true, iff_false]; bv_decide
    · refine ⟨?_, fun out h => by cases h⟩
      simp only [Bool.false_eq_true, iff_false]; bv_decide
    · by_cases hz : (qval c1).extractLsb' 0 4 = 0
      · have hl := (low4 (qval c1)).mpr hz
        simp only [hz, if_true, pure, Option.isSome_some, iff_true, Option.some.injEq]
        refine ⟨by bv_decide, ?_⟩
        rintro out rfl
        exact ⟨List.take_prefix _ _, by simp [bytesOf] <;> decide⟩
      · simp only [hz, if_false, Option.isSome_none, Bool.false_eq_true, iff_false]
        refine ⟨fun h => hz ((low4 _).mp (by bv_decide)), fun out h => by cases h⟩
  · -- `xyz=`
    subst h3
    have hp2 : lastP2 c2 padChar = 0 := by simp [lastP2, padMask, h2]
    have hm2 : m2Of c2 padChar = qval c2 := by simp [m2Of, h2]
    have hm3 : m3Of padChar = 0 := by simp [m3Of]
    simp only [lastErr, lastP3, hp2, lastM2, padMask, if_true, decodeLast, h2, if_false, clsErr_bad qok_pad,
      hm2, hm3, BitVec.and_allOnes, BitVec.not_allOnes, BitVec.not_zero, BitVec.and_zero, BitVec.or_zero,
      Option.bind_eq_bind]
    cases q0 : qok c0 <;> cases q1 : qok c1 <;> cases q2 : qok c2 <;>
      simp only [clsErr_ok, clsErr_bad, q0, q1, q2, dec6_some, dec6_none, Option.bind_none, Option.bind_some,
        Option.isSome_none, BitVec.zero_or]
    · refine ⟨?_, fun out h => by cases h⟩
      simp only [Bool.false_eq_true, iff_false]; bv_decide
    · refine ⟨?_, fun out h => by cases h⟩
      simp only [Bool.false_eq_true, iff_false]; bv_decide
    · refine ⟨?_, fun out h => by cases h⟩
      simp only [Bool.false_eq_true, iff_false]; bv_decide
    · refine ⟨?_, fun out h => by cases h⟩
      simp only [Bool.false_eq_true, iff_false]; bv_decide
    · refine ⟨?_, fun out h => by cases h⟩
      simp only [Bool.false_eq_true, iff_false]; bv_decide
    · refine ⟨?_, fun out h => by cases h⟩
      simp only [Bool.false_eq_true, iff_false]; bv_decide
    · refine ⟨?_, fun out h => by cases h⟩
      simp only [Bool.false_eq_true, iff_false]; bv_decide
    · by_cases hz : (qval c2).extractLsb' 0 2 = 0
      · have hl := (low2 (qval c2)).mpr hz
        simp only [hz, if_true, pure, Option.isSome_some, iff_true, Option.some.injEq]
        refine ⟨by bv_decide, ?_⟩
        rintro out rfl
        exact ⟨List.take_prefix _ _, by simp [bytesOf] <;> decide⟩
      · simp only [hz, if_false, Option.isSome_none, Bool.false_eq_true, iff_false]
        refine ⟨fun h => hz ((low2 _).mp (by bv_decide)), fun out h => by cases h⟩
  · -- `xy=z`
    subst h2
    have hp2 : lastP2 padChar c3 = 0 := by simp [lastP2, padMask, h3]
    have hp3 : lastP3 c3 = 0 := by simp [lastP3, padMask, h3]
    simp only [lastErr, hp3, hp2, decodeLast, h3, if_false, decodeQuad_eq, qok_pad, Bool.and_false,
      Bool.false_and, clsErr_bad qok_pad, BitVec.not_zero, BitVec.and_allOnes, Option.isSome_none,
      Bool.false_eq_true, iff_false]
    exact ⟨by bv_decide, fun out h => by cases h⟩
  · -- `xyzw`
    have hp2 : lastP2 c2 c3 = 0 := by simp [lastP2, padMask, h3]
    have hp3 : lastP3 c3 = 0 := by simp [lastP3, padMask, h3]
    have hm2 : m2Of c2 c3 = qval c2 := by simp [m2Of, h3]
    have hm3 : m3Of c3 = qval c3 := by simp [m3Of, h3]
    simp only [lastErr, hp3, hp2, decodeLast, h3, if_false, decodeQuad_eq, hm2, hm3, BitVec.not_zero,
      BitVec.and_allOnes, BitVec.and_zero, BitVec.or_zero]
    cases q0 : qok c0 <;> cases q1 : qok c1 <;> cases q2 : qok c2 <;> cases q3 : qok c3 <;>
      simp only [clsErr_ok, clsErr_bad, q0, q1, q2, q3, Bool.and_true, Bool.and_false, Bool.false_and,
        if_true, if_false, Option.isSome_none, Option.isSome_some, Bool.false_eq_true, iff_false, iff_true,
        BitVec.zero_or, BitVec.or_zero]
    · exact ⟨by bv_decide, fun out h => by cases h⟩
    · exact ⟨by bv_decide, fun out h => by cases h⟩
    · exact ⟨by bv_decide, fun out h => by cases h⟩
    · exact ⟨by bv_decide, fun out h => by cases h⟩
    · exact ⟨by bv_decide, fun out h => by cases h⟩
    · exact ⟨by bv_decide, fun out h => by cases h⟩
    · exact ⟨by bv_decide, fun out h => by cases h⟩
    · exact ⟨by bv_decide, fun out h => by cases h⟩
    · exact ⟨by bv_decide, fun out h => by cases h⟩
    · exact ⟨by bv_decide, fun out h => by cases h⟩
    · exact ⟨by bv_decide, fun out h => by cases h⟩
    · exact ⟨by bv_decide, fun out h => by cases h⟩
    · exact ⟨by bv_decide, fun out h => by cases h⟩
    · exact ⟨by bv_decide, fun out h => by cases h⟩
    · exact ⟨by bv_decide, fun out h => by cases h⟩
    · refine ⟨by bv_decide, ?_⟩
      rintro out h
      simp only [Option.some.injEq] at h; subst h
      exact ⟨List.prefix_refl _, by simp⟩

end VB64.Arm
