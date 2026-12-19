import VB64.X86.DecodeMain
import VB64.X86.Avx

/-! # x86-64 AVX2 decode -/

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace VB64.X86
open Instr

variable [A : Alphabet]

def decMidIndex : List (VOp × X × X) :=
  match A with
  | .std => [(.movdqa, 4, 0), (.pcmpeqb, 4, 10), (.paddb, 4, 1)]
  | .url => [(.movdqa, 4, 10), (.pcmpgtb, 4, 0), (.paddb, 4, 1)]

def decMidA : List (VOp × X × X) :=
  [(.movdqa, 1, 0), (.psrld 4, 1, 1), (.pand, 1, 7),
   (.movdqa, 2, 0), (.pand, 2, 7),
   (.movdqa, 3, 8), (.pshufb, 3, 2),
   (.movdqa, 4, 9), (.pshufb, 4, 1),
   (.pand, 3, 4), (.por, 6, 3)]

def decMidB : List (VOp × X × X) :=
  [(.movdqa, 5, 11), (.pshufb, 5, 4),
   (.paddb, 0, 5),
   (.pmaddubsw, 0, 12), (.pmaddwd, 0, 13), (.pshufb, 0, 14)]

def decMidL : List (VOp × X × X) := decMidA ++ decMidIndex ++ decMidB

def dAvxLoad : List Instr := [vloadx 0 rsi 0, vinsert 0 rsi 16]
def dAvxStore : List Instr := [vextract 1 0, vstoreq rdi 0 0, vstored2 rdi 8 0, vstoreq rdi 12 1, vstored2 rdi 20 1]
def dAvxAdv : List Instr := [addi rsi 32, addi rdi 24, subi rdx 32]

theorem decSsePre_eq : decSsePre = [loadu 0 rsi 0] ++ ofSse decMidL := by cases A <;> rfl
theorem decAvxBody_eq : decAvxBody = dAvxLoad ++ ofV256 decMidL ++ dAvxStore ++ dAvxAdv := by
  cases A <;> rfl

theorem probe_load (f : X → V) (v : V) : loadV (probe f v) rsi 0 = v := by
  funext i; simp [loadV, probe]; congr 1; exact Fin.ext (Nat.mod_eq_of_lt i.isLt)

theorem decPre_probe (f : X → V) :
    isa.runBlock decSsePre (probe f (f 0)) = { probe f (f 0) with x := vrun decMidL f } := by
  rw [decSsePre_eq, Isa.runBlock_append, sse_run]
  simp only [Isa.runBlock, isa_step, step_loadu, probe_load]
  rw [show (probe f (f 0)).setX 0 (f 0) = probe f (f 0) by
    simp only [State.setX, probe]; congr 1; exact vupd_self f 0]
  rfl

theorem decMid0 (f : X → V) (hR : DRegs (probe f (f 0))) : vrun decMidL f 0 = coreV (f 0) := by
  have := decSsePre_x0 _ hR
  rw [decPre_probe, probe_load] at this
  exact this

theorem decMid6 (f : X → V) (hR : DRegs (probe f (f 0))) :
    vrun decMidL f 6 = lane (· ||| ·) (f 6) (errV (f 0)) := by
  have := decSsePre_x6 _ hR
  rw [decPre_probe, probe_load] at this
  exact this

theorem decMid_frame' : ∀ k : X, 7 ≤ k.val → k ∉ vwrites decMidL := by decide_alphabet

theorem ne0_of_ge7 {k : X} (hk : 7 ≤ k.val) : k ≠ 0 := by rintro rfl; exact absurd hk (by decide)

/-- After the loads and the 20 vector operations. -/
theorem decAvx_mid (s : State) (hR : DRegs s) (hRy : DRegs (ySt s)) :
    let t := isa.runBlock (dAvxLoad ++ ofV256 decMidL) s
    t.x 0 = coreV (loadV s rsi 0) ∧ t.y 0 = coreV (loadV s rsi 16) ∧
    t.x 6 = lane (· ||| ·) (s.x 6) (errV (loadV s rsi 0)) ∧
    t.y 6 = lane (· ||| ·) (s.y 6) (errV (loadV s rsi 16)) ∧
    t.r = s.r ∧ t.mem = s.mem ∧ (∀ k : X, 7 ≤ k.val → t.x k = s.x k ∧ t.y k = s.y k) := by
  intro t
  have e1 : isa.runBlock dAvxLoad s =
      { s with x := vupd s.x 0 (loadV s rsi 0), y := vupd s.y 0 (loadV s rsi 16) } := by
    simp only [dAvxLoad, Isa.runBlock, isa_step, step]
    congr 1 <;> funext i <;> simp only [vupd, loadV] <;> split <;> rfl
  have et : t = { r := s.r, x := vrun decMidL (vupd s.x 0 (loadV s rsi 0)), y := vrun decMidL (vupd s.y 0 (loadV s rsi 16)), mem := s.mem } := by
    show isa.runBlock (dAvxLoad ++ ofV256 decMidL) s = _
    rw [Isa.runBlock_append, e1, v256_run]
  have hx : ∀ k : X, 7 ≤ k.val → vupd s.x 0 (loadV s rsi 0) k = s.x k := fun k hk => by
    simp only [vupd, if_neg (ne0_of_ge7 hk)]
  have hy : ∀ k : X, 7 ≤ k.val → vupd s.y 0 (loadV s rsi 16) k = (ySt s).x k := fun k hk => by
    simp only [vupd, ySt, if_neg (ne0_of_ge7 hk)]
  have rx := dregs_of (s' := probe (vupd s.x 0 (loadV s rsi 0)) (vupd s.x 0 (loadV s rsi 0) 0)) hx hR
  have ry := dregs_of (s' := probe (vupd s.y 0 (loadV s rsi 16)) (vupd s.y 0 (loadV s rsi 16) 0)) hy hRy
  have mx0 := decMid0 (vupd s.x 0 (loadV s rsi 0)) rx
  have mx6 := decMid6 (vupd s.x 0 (loadV s rsi 0)) rx
  have my0 := decMid0 (vupd s.y 0 (loadV s rsi 16)) ry
  have my6 := decMid6 (vupd s.y 0 (loadV s rsi 16)) ry
  have a0 : ∀ (f : X → V) v, vupd f 0 v 0 = v := fun f v => by simp [vupd]
  have a6 : ∀ (f : X → V) v, vupd f 0 v 6 = f 6 := fun f v => by simp [vupd]
  rw [a0] at mx0 mx6 my0 my6
  rw [a6] at mx6 my6
  rw [et]
  refine ⟨mx0, my0, mx6, my6, rfl, rfl, fun k hk => ⟨?_, ?_⟩⟩
  · show vrun _ _ k = _; rw [vrun_frame _ _ _ (decMid_frame' k hk), hx k hk]
  · show vrun _ _ k = _; rw [vrun_frame _ _ _ (decMid_frame' k hk), hy k hk]; rfl

theorem store12' (m : Mem) (a : BitVec 64) (off off8 : Nat) (h8 : off8 = off + 8) (L : List Byte) (hL : 8 ≤ L.length) :
    (m.write (a + BitVec.ofNat 64 off) (L.take 8)).write (a + BitVec.ofNat 64 off8) ((L.drop 8).take 4) =
      m.write (a + BitVec.ofNat 64 off) (L.take 12) := by
  have e : a + BitVec.ofNat 64 off8 = (a + BitVec.ofNat 64 off) + BitVec.ofNat 64 (L.take 8).length := by
    rw [List.length_take, Nat.min_eq_left hL, BitVec.add_assoc, ofNat_add_ofNat, h8]
  rw [e, Mem.write_append _ _ _ _ (by simp; omega), ← List.take_add]

theorem dAvxStore_mem (t : State) : (isa.runBlock dAvxStore t).mem =
    t.mem.write (t.r rdi) ((List.ofFn (t.x 0)).take 12 ++ (List.ofFn (t.y 0)).take 12) := by
  simp only [dAvxStore, Isa.runBlock, isa_step, step]
  rw [if_neg (by decide : ¬ (0 : X) = 1), if_true, store12' _ _ 0 8 rfl _ (by simp),
    store12' _ _ 12 20 rfl _ (by simp), add_ofNat_zero]
  have e := Mem.write_append t.mem (t.r rdi) ((List.ofFn (t.x 0)).take 12) ((List.ofFn (t.y 0)).take 12) (by simp)
  rw [← e]; simp

theorem dAvxStore_r (t : State) : (isa.runBlock dAvxStore t).r = t.r := rfl
theorem dAvxStore_x (t : State) (k : X) (hk : k ≠ 1) :
    (isa.runBlock dAvxStore t).x k = t.x k ∧ (isa.runBlock dAvxStore t).y k = t.y k := by
  simp [dAvxStore, Isa.runBlock, isa_step, step, hk]

theorem dAvxAdv_mem (t : State) : (isa.runBlock dAvxAdv t).mem = t.mem := mem_block (by decide) t
theorem dAvxAdv_x (t : State) : (isa.runBlock dAvxAdv t).x = t.x := x_block_all (by decide) t
theorem dAvxAdv_y (t : State) : (isa.runBlock dAvxAdv t).y = t.y := rfl
theorem dAvxAdv_r (t : State) (r : Reg) (hr : r ∉ [rsi, rdi, rdx]) : (isa.runBlock dAvxAdv t).r r = t.r r :=
  r_block _ (by decide) t r hr
theorem dAvxAdv_rsi (t : State) : (isa.runBlock dAvxAdv t).r rsi = t.r rsi + BitVec.ofNat 64 32 := by
  simp only [dAvxAdv]; rsimp <;> simp [rsi, rdi, rdx]
theorem dAvxAdv_rdi (t : State) : (isa.runBlock dAvxAdv t).r rdi = t.r rdi + BitVec.ofNat 64 24 := by
  simp only [dAvxAdv]; rsimp <;> simp [rsi, rdi, rdx]
theorem dAvxAdv_rdx (t : State) : (isa.runBlock dAvxAdv t).r rdx = t.r rdx - BitVec.ofNat 64 32 := by
  simp only [dAvxAdv]; rsimp <;> simp [rsi, rdi, rdx]

/-- An error seen in either half of the accumulator. -/
def errA (s : State) : Prop := errOf s ∨ ∃ i, s.y 6 i ≠ 0

structure DAvxStep (s s' : State) : Prop where
  mem : ∃ out : List Byte, out.length = 24 ∧ s'.mem = s.mem.write (s.r rdi) out ∧
    ((s.mem.read (s.r rsi) 32).all qok = true → out = decodeBody (s.mem.read (s.r rsi) 32))
  err : errA s' ↔ errA s ∨ (s.mem.read (s.r rsi) 32).all qok = false
  si : s'.r rsi = s.r rsi + BitVec.ofNat 64 32
  di : s'.r rdi = s.r rdi + BitVec.ofNat 64 24
  dx : s'.r rdx = s.r rdx - BitVec.ofNat 64 32
  d8 : s'.r r8 = s.r r8
  xk : ∀ k : X, 7 ≤ k.val → s'.x k = s.x k ∧ s'.y k = s.y k

theorem loadV_read' (s : State) (off : Nat) :
    s.mem.read (s.r rsi + BitVec.ofNat 64 off) 16 = List.ofFn (loadV s rsi off) := by
  simp only [Mem.read]; rfl

theorem read32 (m : Mem) (a : BitVec 64) : m.read a 32 = m.read a 16 ++ m.read (a + BitVec.ofNat 64 16) 16 := by
  rw [Mem.read_take m a 32 16 (by omega), Mem.read_sub m a 32 16 16 (by omega), ← List.take_add,
    List.take_of_length_le (by simp)]

theorem errV_bad (v : V) : (∃ i, errV v i ≠ 0) ↔ (List.ofFn v).all qok = false := by
  rw [← Bool.not_eq_true, all_ofFn_qok]
  simp only [errV_lane, ne_eq, errLane_zero, Classical.not_forall]

theorem core_body (v : V) (h : (List.ofFn v).all qok = true) :
    (List.ofFn (coreV v)).take 12 = decodeBody (List.ofFn v) := by
  rw [coreV_ok _ ((all_ofFn_qok _).mp h), dpack_body]

theorem or4 {a b e f : Prop} : ((a ∨ e) ∨ (b ∨ f)) ↔ ((a ∨ b) ∨ (e ∨ f)) := by
  constructor
  · rintro ((h|h)|(h|h))
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr h)
  · rintro ((h|h)|(h|h))
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inr h)

theorem davx_step (s : State) (hR : DRegs s) (hRy : DRegs (ySt s)) :
    DAvxStep s (isa.runBlock decAvxBody s) := by
  rw [decAvxBody_eq, Isa.runBlock_append, Isa.runBlock_append]
  obtain ⟨p0, q0, p6, q6, pr, pm, pk⟩ := decAvx_mid s hR hRy
  generalize isa.runBlock (dAvxLoad ++ ofV256 decMidL) s = s1 at p0 q0 p6 q6 pr pm pk
  have sm := dAvxStore_mem s1
  have sr := dAvxStore_r s1
  have sx := dAvxStore_x s1
  generalize isa.runBlock dAvxStore s1 = s2 at sm sr sx
  have h0 := loadV_read s
  have h16 := loadV_read' s 16
  refine ⟨⟨(List.ofFn (coreV (loadV s rsi 0))).take 12 ++ (List.ofFn (coreV (loadV s rsi 16))).take 12,
    by simp, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [dAvxAdv_mem, sm, p0, q0, pm, pr]
  · intro hall
    rw [read32, List.all_append, Bool.and_eq_true, h0, h16] at hall
    rw [read32, decodeBody_append _ _ (by simp), h0, h16, core_body _ hall.1, core_body _ hall.2]
  · unfold errA errOf
    rw [dAvxAdv_x, dAvxAdv_y, (sx 6 (by decide)).1, (sx 6 (by decide)).2, p6, q6, por_ne, por_ne,
      errV_bad, errV_bad, read32, List.all_append, Bool.and_eq_false_iff, h0, h16]
    exact or4
  · rw [dAvxAdv_rsi, sr, pr]
  · rw [dAvxAdv_rdi, sr, pr]
  · rw [dAvxAdv_rdx, sr, pr]
  · rw [dAvxAdv_r _ _ (by decide), sr, pr]
  · intro k hk
    have hk1 : k ≠ 1 := by rintro rfl; exact absurd hk (by decide)
    rw [dAvxAdv_x, dAvxAdv_y, (sx k hk1).1, (sx k hk1).2, (pk k hk).1, (pk k hk).2]
    exact ⟨rfl, rfl⟩

/-! ## The loop -/

/-- The state with both halves of the error accumulator folded into `x 6`,
    as `decAvxFold` will do; `DecInv` is stated on this view. -/
def foldSt (s : State) : State := { s with x := vupd s.x 6 (lane (· ||| ·) (s.x 6) (s.y 6)) }

theorem errOf_fold (s : State) : errOf (foldSt s) ↔ errA s := by
  unfold errA errOf
  show (∃ i, lane (· ||| ·) (s.x 6) (s.y 6) i ≠ 0) ↔ _
  exact por_ne _ _

theorem avx_advance {s₀ s s' : State} {j : Nat} {W : List Byte} {pad : Bool} {r : Nat} (hp : DecPre pad s₀) (hI : DecInv r s₀ j W (foldSt s))
    (hc : j + 32 + r ≤ (s₀.r rdx).toNat) (hS : DAvxStep s s') :
    ∃ W', DecInv r s₀ (j + 32) W' (foldSt s') := by
  have hn := (s₀.r rdx).isLt
  have hrd : s.mem.read (s.r rsi) 32 = ((dinp s₀).drop j).take 32 := dec_read (s := foldSt s) hp hI (by omega)
  have di : s.r rdi = s₀.r rdi + BitVec.ofNat 64 (j / 4 * 3) := hI.di
  have si : s.r rsi = s₀.r rsi + BitVec.ofNat 64 j := hI.si
  have dx : s.r rdx = BitVec.ofNat 64 ((s₀.r rdx).toNat - j) := hI.dx
  have d8 : s.r r8 = s₀.r rdi := hI.d8
  have im : s.mem = s₀.mem.write (s₀.r rdi) W := hI.mem
  have ie : errA s ↔ ((dinp s₀).take j).all qok = false := (errOf_fold s).symm.trans hI.err
  obtain ⟨out, hlen, hm, hok⟩ := hS.mem
  refine ⟨W ++ out, by have := hI.mod4; omega, by omega, hI.n4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show s'.r rdi = _
    rw [hS.di, di, BitVec.add_assoc, ofNat_add_ofNat]
    congr 2; have := hI.mod4; omega
  · show s'.r rsi = _
    rw [hS.si, si, BitVec.add_assoc, ofNat_add_ofNat]
  · show s'.r rdx = _
    rw [hS.dx, dx, ofNat_sub_ofNat _ _ (by omega) (by omega)]
    congr 1
  · show s'.r r8 = _
    rw [hS.d8, d8]
  · rw [List.length_append, hI.wlen, hlen]; have := hI.mod4; omega
  · show s'.mem = _
    rw [hm, di, im, ← hI.wlen, Mem.write_append]
    rw [hlen, hI.wlen]; have := hp.dst; have := decCap_ge pad (s₀.r rdx).toNat; have := hI.mod4; omega
  · intro hall
    rw [VB64.all_take_add, Bool.and_eq_true] at hall
    rw [take_add_chunk, decodeBody_append _ _ (by simp; have := hI.mod4; omega), ← hI.wok hall.1,
      hok (by rw [hrd]; exact hall.2), hrd]
  · rw [errOf_fold, VB64.all_take_add, ← hrd, Bool.and_eq_false_iff, ← ie, hS.err]

theorem davx_consts {r : Nat} {s₀ s : State} (h : DecInv r s₀ 0 [] s) :
    DecInv r s₀ 0 [] (foldSt (isa.runBlock decAvxConsts s)) ∧ DRegs (isa.runBlock decAvxConsts s) ∧
      DRegs (ySt (isa.runBlock decAvxConsts s)) := by
  have hz : ∀ i, s.x 6 i = 0 := by
    intro i
    exact Classical.byContradiction fun hne => by
      have := h.err.mp ⟨i, hne⟩
      simp at this
  refine ⟨decInv_frame (s := s) (s' := foldSt (isa.runBlock decAvxConsts s))
    (fun r => r_block (is := decAvxConsts) [] (by decide_alphabet) s r (by simp))
    (mem_block (is := decAvxConsts) (by decide_alphabet) s) ?_ h, ?_, ?_⟩
  · funext i
    simp [foldSt, vupd, decAvxConsts, Isa.runBlock, isa_step, step, vopF, lane, hz]
  · constructor <;> simp [decAvxConsts, Isa.runBlock, isa_step, step]
  · constructor <;> simp [decAvxConsts, Isa.runBlock, isa_step, step, ySt]

theorem davx_fold {s₀ s : State} {j : Nat} {W : List Byte} {r : Nat} (h : DecInv r s₀ j W (foldSt s)) (hR : DRegs s) :
    DecInv r s₀ j W (isa.runBlock decAvxFold s) ∧ DRegs (isa.runBlock decAvxFold s) := by
  refine ⟨decInv_frame (s := foldSt s) (fun r => r_block [] (by decide) s r (by simp)) (mem_block (by decide) s) ?_ h,
    dregs_of (fun k hk => x_block [5, 6] (by decide) s k ?_) hR⟩
  · funext i
    simp [foldSt, vupd, decAvxFold, Isa.runBlock, isa_step, step, State.setX, lane]
  · simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro (rfl | rfl) <;> revert hk <;> decide

/-- Functional correctness of `vb64_decode_avx2`, with the same guarantees
    as `decodeScalar_correct`. -/
theorem decodeAvx2_correct (s₀ : State) (hp : DecPre true s₀) :
    isa.Terminates decodeAvx2 s₀ (fun s' =>
      ∃ W : List Byte, W.length ≤ decCap true (s₀.r rdx).toNat ∧ s'.mem = s₀.mem.write (s₀.r rdi) W ∧
        match VB64.decode (s₀.mem.read (s₀.r rsi) (s₀.r rdx).toNat) with
        | some out => out <+: W ∧ s'.r rax = BitVec.ofNat 64 out.length
        | none => s'.r rax = BitVec.allOnes 64) := by
  have hn := (s₀.r rdx).isLt
  apply decodeWith_correct _ s₀ hp
  intro s₁ h₁
  apply Isa.seq_rule (fun t => DecInv 4 s₀ 0 [] (foldSt t) ∧ DRegs t ∧ DRegs (ySt t))
    (Isa.block_rule (davx_consts h₁))
  rintro s₂ ⟨h₂, hR₂, hRy₂⟩
  apply Isa.seq_rule (fun t => ∃ j W, DecInv 4 s₀ j W (foldSt t) ∧ DRegs t)
  · refine (Isa.while_rule (M := isa) (fun k t => (∃ W, DecInv 4 s₀ (32 * k) W (foldSt t)) ∧ DRegs t ∧ DRegs (ySt t))
      ((s₀.r rdx).toNat + 1) ?_ ?_ 0 s₂ ⟨⟨[], by simpa using h₂⟩, hR₂, hRy₂⟩).mono ?_
    · rintro k s ⟨⟨W, hI⟩, -⟩ ht
      rw [test_geu (by omega) (by omega) (show s.r rdx = _ from hI.dx)] at ht; simp at ht; have := hI.le; omega
    · rintro k s ⟨⟨W, hI⟩, hR, hRy⟩ ht
      rw [test_geu (by omega) (by omega) (show s.r rdx = _ from hI.dx)] at ht; simp at ht
      apply Isa.block_rule
      have hS := davx_step s hR hRy
      obtain ⟨W', hI'⟩ := avx_advance hp hI (by have := hI.le; omega) hS
      rw [show 32 * k + 32 = 32 * (k + 1) by omega] at hI'
      exact ⟨⟨W', hI'⟩, dregs_of (fun k hk => (hS.xk k hk).1) hR,
        dregs_of (s := ySt s) (s' := ySt (isa.runBlock decAvxBody s)) (fun k hk => (hS.xk k hk).2) hRy⟩
    · rintro s ⟨k, ⟨⟨W, hk⟩, hR, -⟩, -⟩; exact ⟨_, _, hk, hR⟩
  rintro s₃ ⟨j, W, h₃, hR₃⟩
  apply Isa.seq_rule (fun t => ∃ j W, DecInv 4 s₀ j W t ∧ DRegs t)
    (Isa.block_rule ⟨j, W, davx_fold h₃ hR₃⟩)
  intro s h; exact dec_sse_part hp s h

end VB64.X86
