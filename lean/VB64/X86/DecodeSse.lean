import VB64.X86.DecodeProof

/-! # x86-64 decode: the 16-char SSSE3 block -/

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace VB64.X86
open Instr

variable [A : Alphabet]

/-- Error lane: nonzero iff the char is outside the alphabet. -/
def errLane (c : Byte) : Byte :=
  pshufbV (vecOf decLutLo) (fun _ => c &&& 0x0f) 0 &&& pshufbV (vecOf decLutHi) (fun _ => c >>> 4) 0

theorem errLane_zero : ∀ c : Byte, errLane c = 0 ↔ qok c = true := by decide_alphabet

/-- What `decIndex` adds to the high nibble. -/
def cmpLane (c : Byte) : Byte :=
  match A with
  | .std => if c = 0x2f then 0xFF else 0
  | .url => if c.slt 0x5f then 0xFF else 0

/-- Value lane: the sextet, for alphabet chars. -/
def valLane (c : Byte) : Byte :=
  c + pshufbV (vecOf decLutRoll) (fun _ => cmpLane c + (c >>> 4)) 0

theorem valLane_ok : ∀ c : Byte, qok c = true → valLane c = (qval c).setWidth 8 := by decide_alphabet


set_option maxHeartbeats 1000000 in
theorem hi_lane (v : V) (i : Fin 16) : lane (· &&& ·) (psrldV v 4) (vecOf (splat 0x0f)) i = v i >>> 4 := by
  obtain ⟨n, hn⟩ := i
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n
  all_goals first
    | omega
    | (simp only [lane, psrldV, ofW32, w32, vecOf_splat]
       simp only [Nat.reduceDiv, Nat.reduceMod, Nat.reduceMul, Nat.reduceAdd]
       bv_decide)

theorem toInt_40 : (BitVec.ofNat 8 64).toInt = 64 := by decide
theorem toInt_01 : (BitVec.ofNat 8 1).toInt = 1 := by decide

theorem madd1 (x y : BitVec 6) :
    satS16 (((x.setWidth 8).toNat : Int) * 64 + ((y.setWidth 8).toNat : Int) * 1) =
      x.setWidth 16 * 64 + y.setWidth 16 := by
  have hx := x.isLt; have hy := y.isLt
  simp only [satS16, BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have h1 : max (-32768 : Int) (min 32767 ((x.toNat : Int) * 64 + (y.toNat : Int) * 1)) =
      ((x.toNat * 64 + y.toNat : Nat) : Int) := by omega
  rw [h1, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth]

theorem maddubsw_q (u : Fin 16 → BitVec 6) :
    maddubswV (fun i => (u i).setWidth 8) (vecOf (words 0x0140)) =
      ofW16 fun j => (u ⟨2 * j.val, by omega⟩).setWidth 16 * 64 + (u ⟨2 * j.val + 1, by omega⟩).setWidth 16 := by
  unfold maddubswV
  congr 1; funext j
  simp only [vecOf_words]
  have e0 : 2 * j.val % 2 = 0 := by omega
  have e1 : (2 * j.val + 1) % 2 = 1 := by omega
  simp only [e0, e1]
  simp only [Nat.mul_zero, Nat.mul_one, Nat.shiftRight_zero, Nat.reduceShiftRight, Nat.reduceMod, toInt_40, toInt_01]
  exact madd1 _ _

theorem w16_ofW16 (f : Fin 8 → BitVec 16) (k : Fin 8) : w16 (ofW16 f) k = f k := by
  simp only [w16, ofW16]
  have e0 : 2 * k.val / 2 = k.val := by omega
  have e1 : (2 * k.val + 1) / 2 = k.val := by omega
  have e2 : 2 * k.val % 2 = 0 := by omega
  have e3 : (2 * k.val + 1) % 2 = 1 := by omega
  simp only [e0, e1, e2, e3, Fin.eta]
  generalize f k = x
  bv_decide

theorem w16_d_even (j : Fin 4) : w16 (vecOf (dwords 0x00011000)) ⟨2 * j.val, by omega⟩ = 0x1000 := by
  simp only [w16, vecOf_dwords]
  have e0 : (2 * (2 * j.val) + 1) % 4 = 1 := by omega
  have e1 : (2 * (2 * j.val)) % 4 = 0 := by omega
  simp only [e0, e1]; decide
theorem w16_d_odd (j : Fin 4) : w16 (vecOf (dwords 0x00011000)) ⟨2 * j.val + 1, by omega⟩ = 0x0001 := by
  simp only [w16, vecOf_dwords]
  have e0 : (2 * (2 * j.val + 1) + 1) % 4 = 3 := by omega
  have e1 : (2 * (2 * j.val + 1)) % 4 = 2 := by omega
  simp only [e0, e1]; decide

theorem toInt_small (p : BitVec 16) (h : p.toNat < 4096) : p.toInt = p.toNat := by
  simp only [BitVec.toInt]; rw [if_pos (by omega)]

theorem madd2 (p q : BitVec 16) (hp : p.toNat < 4096) (hq : q.toNat < 4096) :
    BitVec.ofInt 32 (p.toInt * (0x1000 : BitVec 16).toInt + q.toInt * (0x0001 : BitVec 16).toInt) =
      p.setWidth 32 * 4096 + q.setWidth 32 := by
  rw [toInt_small p hp, toInt_small q hq, show (0x1000 : BitVec 16).toInt = 4096 by decide,
    show (0x0001 : BitVec 16).toInt = 1 by decide]
  rw [show (p.toNat : Int) * 4096 + (q.toNat : Int) * 1 = ((p.toNat * 4096 + q.toNat : Nat) : Int) by omega,
    BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth]

theorem grp16_lt (a b : BitVec 6) : (a.setWidth 16 * 64 + b.setWidth 16).toNat < 4096 := by
  have := a.isLt; have := b.isLt
  simp [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_setWidth]; omega

theorem maddwd_q (f : Fin 8 → BitVec 16) (hf : ∀ k, (f k).toNat < 4096) :
    maddwdV (ofW16 f) (vecOf (dwords 0x00011000)) =
      ofW32 fun j => (f ⟨2 * j.val, by omega⟩).setWidth 32 * 4096 + (f ⟨2 * j.val + 1, by omega⟩).setWidth 32 := by
  unfold maddwdV
  congr 1; funext j
  simp only [w16_ofW16, w16_d_even, w16_d_odd]
  exact madd2 _ _ (hf _) (hf _)

def f16 (u : Fin 16 → BitVec 6) (k : Fin 8) : BitVec 16 :=
  (u ⟨2 * k.val, by omega⟩).setWidth 16 * 64 + (u ⟨2 * k.val + 1, by omega⟩).setWidth 16
def g32 (u : Fin 16 → BitVec 6) (j : Fin 4) : BitVec 32 :=
  (f16 u ⟨2 * j.val, by omega⟩).setWidth 32 * 4096 + (f16 u ⟨2 * j.val + 1, by omega⟩).setWidth 32
def dpack (u : Fin 16 → BitVec 6) : V := pshufbV (ofW32 (g32 u)) (vecOf decPack)

set_option maxHeartbeats 1000000 in
theorem dpack_lane (u : Fin 16 → BitVec 6) (g j : Nat) (hg : g < 4) (hj : j < 3) :
    dpack u ⟨3 * g + j, by omega⟩ = (bytesOf (u ⟨4 * g, by omega⟩ ++ u ⟨4 * g + 1, by omega⟩ ++
      u ⟨4 * g + 2, by omega⟩ ++ u ⟨4 * g + 3, by omega⟩)).getD j 0 := by
  rcases g with _ | _ | _ | _ | g <;> rcases j with _ | _ | _ | j
  all_goals first
    | omega
    | (simp only [dpack, pshufbV, ofW32, g32, f16, bytesOf, vecOf_eq, decPack, bytes16]
       simp (config := {decide := true}) [List.getD_cons_succ, List.getD_cons_zero]
       bv_decide)

def dSseAdv : List Instr := [addi rsi 16, addi rdi 12, subi rdx 16]

structure DRegs (s : State) : Prop where
  c7 : s.x 7 = vecOf (splat 0x0f)
  c8 : s.x 8 = vecOf decLutLo
  c9 : s.x 9 = vecOf decLutHi
  c10 : s.x 10 = vecOf (splat decCmp)
  c11 : s.x 11 = vecOf decLutRoll
  c12 : s.x 12 = vecOf (words 0x0140)
  c13 : s.x 13 = vecOf (dwords 0x00011000)
  c14 : s.x 14 = vecOf decPack

def hiV (v : V) : V := lane (· &&& ·) (psrldV v 4) (vecOf (splat 0x0f))
def errV (v : V) : V :=
  lane (· &&& ·) (pshufbV (vecOf decLutLo) (lane (· &&& ·) v (vecOf (splat 0x0f)))) (pshufbV (vecOf decLutHi) (hiV v))
def valV (v : V) : V :=
  lane (· + ·) v (pshufbV (vecOf decLutRoll)
    (lane (· + ·) (fun i => cmpLane (v i)) (hiV v)))
def coreV (v : V) : V :=
  pshufbV (maddwdV (maddubswV (valV v) (vecOf (words 0x0140))) (vecOf (dwords 0x00011000))) (vecOf decPack)

theorem errV_lane (v : V) (i : Fin 16) : errV v i = errLane (v i) := by
  have h := hi_lane v i
  rw [lane_apply, vecOf_splat] at h
  simp only [errV, hiV, errLane, lane_apply]
  simp only [pshufbV, lane_apply, vecOf_splat, h]
  rfl

theorem valV_lane (v : V) (i : Fin 16) : valV v i = valLane (v i) := by
  have h := hi_lane v i
  rw [lane_apply, vecOf_splat] at h
  simp only [valV, hiV, valLane, lane_apply]
  simp only [pshufbV, lane_apply, vecOf_splat, h]

theorem coreV_ok (v : V) (h : ∀ i, qok (v i) = true) : coreV v = dpack (fun i => qval (v i)) := by
  have hv : valV v = fun i => (qval (v i)).setWidth 8 := by
    funext i; rw [valV_lane, valLane_ok _ (h i)]
  unfold coreV dpack
  rw [hv, maddubsw_q, maddwd_q _ (fun k => grp16_lt _ _)]
  rfl

def decSsePre : List Instr := decSseBody.take 21
theorem decSseBody_split : decSseBody = decSsePre ++ [storeq rdi 0 0, psrldq 0 8, stored rdi 8 0] ++ dSseAdv := by
  cases A <;> rfl

omit A in
theorem cmp_std (v : V) : lane (fun a b => if a = b then (0xFF : Byte) else 0) v (vecOf (splat (@decCmp .std))) =
    fun i => @cmpLane .std (v i) := by
  funext i; simp [lane, vecOf_splat, cmpLane, decCmp, char63]
omit A in
theorem cmp_url (v : V) : lane (fun a b => if b.slt a then (0xFF : Byte) else 0) (vecOf (splat (@decCmp .url))) v =
    fun i => @cmpLane .url (v i) := by
  funext i; simp [lane, vecOf_splat, cmpLane, decCmp, char63]

theorem decSsePre_x0 (s : State) (hR : DRegs s) :
    (isa.runBlock decSsePre s).x 0 = coreV (loadV s rsi 0) := by
  obtain ⟨c7, c8, c9, c10, c11, c12, c13, c14⟩ := hR
  cases A <;>
  · simp only [decSsePre, decSseBody, decIndex, List.cons_append, List.nil_append, List.take]
    vsimp
    simp only [c7, c8, c9, c10, c11, c12, c13, c14, coreV, valV, hiV, ← cmp_std, ← cmp_url]
    simp (config := {decide := true})

theorem decSsePre_x6 (s : State) (hR : DRegs s) :
    (isa.runBlock decSsePre s).x 6 = lane (· ||| ·) (s.x 6) (errV (loadV s rsi 0)) := by
  obtain ⟨c7, c8, c9, c10, c11, c12, c13, c14⟩ := hR
  cases A <;>
  · simp only [decSsePre, decSseBody, decIndex, List.cons_append, List.nil_append, List.take]
    vsimp
    simp only [c7, c8, c9, c10, c11, c12, c13, c14, errV, hiV]
    simp (config := {decide := true})

theorem decSsePre_r (s : State) (r : Reg) : (isa.runBlock decSsePre s).r r = s.r r :=
  r_block [] (by decide_alphabet) s r (by simp)
theorem decSsePre_mem (s : State) : (isa.runBlock decSsePre s).mem = s.mem := mem_block (by decide_alphabet) s
theorem decSsePre_x (s : State) (k : X) (hk : 7 ≤ k.val) : (isa.runBlock decSsePre s).x k = s.x k :=
  x_block [0, 1, 2, 3, 4, 5, 6] (by decide_alphabet) s k (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; intro h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> revert hk <;> decide)

theorem store12 (m : Mem) (a : BitVec 64) (x : V) :
    (m.write (a + BitVec.ofNat 64 0) ((List.ofFn x).take 8)).write (a + BitVec.ofNat 64 8)
      ((List.ofFn (psrldqV x 8)).take 4) = m.write a ((List.ofFn x).take 12) := by
  rw [add_ofNat_zero]
  have e : (List.ofFn x).take 12 = (List.ofFn x).take 8 ++ (List.ofFn (psrldqV x 8)).take 4 := by
    simp [List.ofFn_succ, psrldqV, List.take]
  rw [e, ← Mem.write_append _ _ _ _ (by simp)]
  simp

def dStore : List Instr := [storeq rdi 0 0, psrldq 0 8, stored rdi 8 0]
theorem dStore_mem (t : State) : (isa.runBlock dStore t).mem = t.mem.write (t.r rdi) ((List.ofFn (t.x 0)).take 12) := by
  rw [← store12]; simp only [dStore]; vsimp; simp [rdi]
theorem dStore_r (t : State) (r : Reg) : (isa.runBlock dStore t).r r = t.r r := r_block [] (by decide) t r (by simp)
theorem dStore_x (t : State) (k : X) (hk : k ≠ 0) : (isa.runBlock dStore t).x k = t.x k :=
  x_block [0] (by decide) t k (by simpa using hk)

theorem dSseAdv_mem (t : State) : (isa.runBlock dSseAdv t).mem = t.mem := mem_block (by decide) t
theorem dSseAdv_x (t : State) : (isa.runBlock dSseAdv t).x = t.x := x_block_all (by decide) t
theorem dSseAdv_r (t : State) (r : Reg) (hr : r ∉ [rsi, rdi, rdx]) : (isa.runBlock dSseAdv t).r r = t.r r :=
  r_block _ (by decide) t r hr
theorem dSseAdv_rsi (t : State) : (isa.runBlock dSseAdv t).r rsi = t.r rsi + BitVec.ofNat 64 16 := by
  simp only [dSseAdv]; rsimp <;> simp [rsi, rdi, rdx]
theorem dSseAdv_rdi (t : State) : (isa.runBlock dSseAdv t).r rdi = t.r rdi + BitVec.ofNat 64 12 := by
  simp only [dSseAdv]; rsimp <;> simp [rsi, rdi, rdx]
theorem dSseAdv_rdx (t : State) : (isa.runBlock dSseAdv t).r rdx = t.r rdx - BitVec.ofNat 64 16 := by
  simp only [dSseAdv]; rsimp <;> simp [rsi, rdi, rdx]

theorem loadV_read (s : State) : s.mem.read (s.r rsi) 16 = List.ofFn (loadV s rsi 0) := by
  simp only [Mem.read]; congr 1; funext i; simp only [loadV, add_ofNat_zero]

theorem all_ofFn_qok (v : V) : (List.ofFn v).all qok = true ↔ ∀ i, qok (v i) = true := by
  rw [List.all_eq_true]; constructor
  · intro h i; exact h _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
  · intro h a ha; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha; exact h i

theorem dpack_body (v : V) :
    (List.ofFn (dpack (fun i => qval (v i)))).take 12 = decodeBody (List.ofFn v) := by
  apply eq_decodeBody_of _ _ 4 (by simp) (by simp)
  intro i hi j hj hp
  simp only [List.getElem_take, List.getElem_ofFn]
  rw [show (⟨3 * i + j, by simp at hp; omega⟩ : Fin 16) = ⟨3 * i + j, by omega⟩ from rfl, dpack_lane _ i j hi hj]
  simp only [dgrp, quadBytes, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [show 4 * i < 16 by omega, show 4 * i + 1 < 16 by omega, show 4 * i + 2 < 16 by omega,
    show 4 * i + 3 < 16 by omega]

structure DSseStep (s s' : State) : Prop where
  mem : ∃ out : List Byte, out.length = 12 ∧ s'.mem = s.mem.write (s.r rdi) out ∧
    ((s.mem.read (s.r rsi) 16).all qok = true → out = decodeBody (s.mem.read (s.r rsi) 16))
  err : errOf s' ↔ errOf s ∨ (s.mem.read (s.r rsi) 16).all qok = false
  si : s'.r rsi = s.r rsi + BitVec.ofNat 64 16
  di : s'.r rdi = s.r rdi + BitVec.ofNat 64 12
  dx : s'.r rdx = s.r rdx - BitVec.ofNat 64 16
  d8 : s'.r r8 = s.r r8
  d9 : s'.r r9 = s.r r9
  xk : ∀ k : X, 7 ≤ k.val → s'.x k = s.x k

theorem dsse_step (s : State) (hR : DRegs s) : DSseStep s (isa.runBlock decSseBody s) := by
  rw [decSseBody_split, Isa.runBlock_append, Isa.runBlock_append]
  have p0 := decSsePre_x0 s hR
  have p6 := decSsePre_x6 s hR
  have pr := decSsePre_r s
  have pm := decSsePre_mem s
  have px := decSsePre_x s
  generalize isa.runBlock decSsePre s = s1 at p0 p6 pr pm px
  show DSseStep s (isa.runBlock dSseAdv (isa.runBlock dStore s1))
  have sm := dStore_mem s1
  have sr := dStore_r s1
  have sx := dStore_x s1
  generalize isa.runBlock dStore s1 = s2 at sm sr sx
  have hv := loadV_read s
  refine ⟨⟨(List.ofFn (coreV (loadV s rsi 0))).take 12, by simp, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [dSseAdv_mem, sm, p0, pm, pr]
  · intro hall
    rw [hv] at hall ⊢
    rw [coreV_ok _ ((all_ofFn_qok _).mp hall), dpack_body]
  · unfold errOf
    rw [dSseAdv_x, sx 6 (by decide), p6, por_ne, hv]
    have : (∃ i, errV (loadV s rsi 0) i ≠ 0) ↔ (List.ofFn (loadV s rsi 0)).all qok = false := by
      rw [← Bool.not_eq_true, all_ofFn_qok]
      simp only [errV_lane, ne_eq, errLane_zero, Classical.not_forall]
    rw [this]
  · rw [dSseAdv_rsi, sr, pr]
  · rw [dSseAdv_rdi, sr, pr]
  · rw [dSseAdv_rdx, sr, pr]
  · rw [dSseAdv_r _ _ (by decide), sr, pr]
  · rw [dSseAdv_r _ _ (by decide), sr, pr]
  · intro k hk
    rw [dSseAdv_x, sx k (by rintro rfl; revert hk; decide), px k hk]

end VB64.X86
