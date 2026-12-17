import VB64.X86_32.Safety

/-! # i686: what the prologue and epilogue do to the stack -/

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace VB64.X86_32
open Instr

/-- Two byte ranges do not overlap. -/
def Disj (a : BitVec 32) (la : Nat) (b : BitVec 32) (lb : Nat) : Prop :=
  a.toNat + la ≤ b.toNat ∨ b.toNat + lb ≤ a.toNat

theorem leBytes_dw (l : List Byte) (i : Nat) :
    leBytes (dw l i) 4 = [l.getD (4 * i) 0, l.getD (4 * i + 1) 0, l.getD (4 * i + 2) 0, l.getD (4 * i + 3) 0] := by
  simp only [leBytes, dw, List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ, List.cons.injEq, and_true]
  generalize l.getD (4 * i) 0 = a; generalize l.getD (4 * i + 1) 0 = b
  generalize l.getD (4 * i + 2) 0 = c; generalize l.getD (4 * i + 3) 0 = d
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> bv_decide

theorem tbl_bytes (l : List Byte) (h : l.length = 16) :
    leBytes (dw l 0) 4 ++ leBytes (dw l 1) 4 ++ leBytes (dw l 2) 4 ++ leBytes (dw l 3) 4 = l := by
  match l, h with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15], _ =>
    simp only [leBytes_dw]; rfl

theorem sub4 (a : BitVec 32) (k : Nat) :
    a - BitVec.ofNat 32 k - 4 + BitVec.ofNat 32 4 = a - BitVec.ofNat 32 k := by
  bv_omega

theorem step_push' (s : State) (r : Reg) :
    (step (.push r) s).r esp = s.r esp - 4 ∧
    (step (.push r) s).mem = s.mem.write (s.r esp - 4) (leBytes (s.r r) 4) ∧
    (∀ q, q ≠ esp → (step (.push r) s).r q = s.r q) ∧ (step (.push r) s).x = s.x := by
  refine ⟨?_, rfl, ?_, rfl⟩
  · simp [step]
  · intro q hq; simp [step, State.setR, hq]

theorem step_pushi' (s : State) (k : BitVec 32) :
    (step (.pushi k) s).r esp = s.r esp - 4 ∧
    (step (.pushi k) s).mem = s.mem.write (s.r esp - 4) (leBytes k 4) ∧
    (∀ q, q ≠ esp → (step (.pushi k) s).r q = s.r q) ∧ (step (.pushi k) s).x = s.x := by
  refine ⟨?_, rfl, ?_, rfl⟩
  · simp [step]
  · intro q hq; simp [step, State.setR, hq]

/-- Effect of a block of pushes: esp drops by the bytes pushed, memory gets them. -/
structure Pushed (bytes : List Byte) (s s' : State) : Prop where
  sp : s'.r esp = s.r esp - BitVec.ofNat 32 bytes.length
  mem : s'.mem = s.mem.write (s.r esp - BitVec.ofNat 32 bytes.length) bytes
  r : ∀ q, q ≠ esp → s'.r q = s.r q
  x : s'.x = s.x

theorem pushed_trans {b₁ b₂ : List Byte} {s₁ s₂ s₃ : State} (h₁ : Pushed b₁ s₁ s₂) (h₂ : Pushed b₂ s₂ s₃)
    (hl : b₂.length + b₁.length < 2 ^ 32) : Pushed (b₂ ++ b₁) s₁ s₃ := by
  refine ⟨?_, ?_, fun q hq => by rw [h₂.r q hq, h₁.r q hq], by rw [h₂.x, h₁.x]⟩
  · rw [h₂.sp, h₁.sp, List.length_append, ← ofNat_add_ofNat]; bv_omega
  · rw [h₂.mem, h₁.sp, h₁.mem, List.length_append]
    have e : s₁.r esp - BitVec.ofNat 32 b₁.length = (s₁.r esp - BitVec.ofNat 32 b₁.length -
        BitVec.ofNat 32 b₂.length) + BitVec.ofNat 32 b₂.length := by bv_omega
    conv => lhs; arg 1; rw [e]
    rw [Mem.write_prepend _ _ _ _ hl]
    congr 1; rw [← ofNat_add_ofNat]; bv_omega

theorem pushed_nil (s : State) : Pushed [] s s := ⟨by simp, by simp [Mem.write_nil], fun _ _ => rfl, rfl⟩

theorem pushed_pushi (k : BitVec 32) (s : State) : Pushed (leBytes k 4) s (step (.pushi k) s) := by
  obtain ⟨a, b, c, d⟩ := step_pushi' s k
  exact ⟨by rw [a]; simp, by rw [b]; simp, c, d⟩

theorem pushed_push (r : Reg) (s : State) : Pushed (leBytes (s.r r) 4) s (step (.push r) s) := by
  obtain ⟨a, b, c, d⟩ := step_push' s r
  exact ⟨by rw [a]; simp, by rw [b]; simp, c, d⟩

theorem pushed_cons {i : Instr} {is : List Instr} {b₁ b₂ : List Byte} {s : State}
    (h₁ : Pushed b₁ s (step i s)) (h₂ : Pushed b₂ (step i s) (isa.runBlock is (step i s)))
    (hl : b₂.length + b₁.length < 2 ^ 32) : Pushed (b₂ ++ b₁) s (isa.runBlock (i :: is) s) :=
  pushed_trans h₁ h₂ hl

theorem pushTbl_pushed (l : List Byte) (hl : l.length = 16) (s : State) :
    Pushed l s (isa.runBlock (pushTbl l) s) := by
  have := pushed_cons (pushed_pushi _ _) (pushed_cons (pushed_pushi _ _) (pushed_cons (pushed_pushi _ _)
    (pushed_cons (pushed_pushi _ _) (pushed_nil _) (by simp)) (by simp)) (by simp)) (by simp)
    (i := .pushi (dw l 3)) (is := [.pushi (dw l 2), .pushi (dw l 1), .pushi (dw l 0)]) (s := s)
  simp only [List.append_nil] at this
  have e := tbl_bytes l hl
  simp only [List.append_assoc] at e this
  rw [e] at this
  exact this

theorem pushed_append {is js : List Instr} {b₁ b₂ : List Byte} {s : State}
    (h₁ : Pushed b₁ s (isa.runBlock is s)) (h₂ : Pushed b₂ (isa.runBlock is s) (isa.runBlock js (isa.runBlock is s)))
    (hl : b₂.length + b₁.length < 2 ^ 32) : Pushed (b₂ ++ b₁) s (isa.runBlock (is ++ js) s) := by
  rw [Isa.runBlock_append]; exact pushed_trans h₁ h₂ hl

theorem pushTbls_pushed (tbls : List (List Byte)) (hl : ∀ l ∈ tbls, l.length = 16)
    (hn : 16 * tbls.length < 2 ^ 32) (s : State) :
    Pushed tbls.flatten s (isa.runBlock (tbls.reverse.flatMap pushTbl) s) := by
  induction tbls generalizing s with
  | nil => exact pushed_nil s
  | cons l ls ih =>
    simp only [List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.flatten_cons]
    have h1 := ih (fun l h => hl l (List.mem_cons_of_mem _ h)) (by simp at hn; omega) s
    have h2 := pushTbl_pushed l (hl l (List.mem_cons_self ..)) (isa.runBlock (ls.reverse.flatMap pushTbl) s)
    have hlen : ls.flatten.length = 16 * ls.length := by
      rw [List.length_flatten]
      have : ∀ l ∈ ls, l.length = 16 := fun l h => hl l (List.mem_cons_of_mem _ h)
      clear ih hn h1 h2 hl
      induction ls with
      | nil => rfl
      | cons a as iha =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        rw [this a (List.mem_cons_self ..), iha (fun l h => this l (List.mem_cons_of_mem _ h))]; omega
    exact pushed_append h1 h2 (by rw [hl l (List.mem_cons_self ..), hlen]; simp at hn; omega)

def saveBytes (s : State) : List Byte :=
  leBytes (s.r edi) 4 ++ leBytes (s.r esi) 4 ++ leBytes (s.r ebx) 4 ++ leBytes (s.r ebp) 4

theorem savePush_pushed (s : State) : Pushed (saveBytes s) s (isa.runBlock savePush s) := by
  have p1 := pushed_push ebp s
  generalize e1 : step (.push ebp) s = s1 at p1
  have p2 := pushed_push ebx s1
  generalize e2 : step (.push ebx) s1 = s2 at p2
  have p3 := pushed_push esi s2
  generalize e3 : step (.push esi) s2 = s3 at p3
  have p4 := pushed_push edi s3
  generalize e4 : step (.push edi) s3 = s4 at p4
  have q := pushed_trans (pushed_trans (pushed_trans p1 p2 (by simp)) p3 (by simp)) p4 (by simp)
  have h : isa.runBlock savePush s = s4 := by
    subst e1 e2 e3 e4; rfl
  rw [h]
  have r3 : s3.r edi = s.r edi := by rw [p3.r _ (by decide), p2.r _ (by decide), p1.r _ (by decide)]
  have r2 : s2.r esi = s.r esi := by rw [p2.r _ (by decide), p1.r _ (by decide)]
  have r1 : s1.r ebx = s.r ebx := by rw [p1.r _ (by decide)]
  rw [r3, r2, r1] at q
  simpa [saveBytes, List.append_assoc] using q

theorem flatten_len (tbls : List (List Byte)) (hl : ∀ l ∈ tbls, l.length = 16) :
    tbls.flatten.length = 16 * tbls.length := by
  induction tbls with
  | nil => rfl
  | cons a as iha =>
    simp only [List.flatten_cons, List.length_append, List.length_cons]
    rw [hl a (List.mem_cons_self ..), iha (fun l h => hl l (List.mem_cons_of_mem _ h))]; omega

theorem frameSize_lt (tbls : List (List Byte)) (h : tbls.length < 2 ^ 20) : frameSize tbls < 2 ^ 32 := by
  unfold frameSize; omega

/-- What the prologue (and a setup block that only writes eax..ebx and xmm
    registers) leaves behind. -/
theorem prologue_facts (tbls : List (List Byte)) (extra : List Instr)
    (hl : ∀ l ∈ tbls, l.length = 16) (hn : tbls.length < 2 ^ 20)
    (hw : extra.all (rIn [eax, ecx, edx, ebx]) = true) (hs : extra.all noStore = true)
    (hpush : (tbls.reverse.flatMap pushTbl).all (rIn [esp]) = true) (s : State) :
    let t := isa.runBlock (prologue tbls ++ extra) s
    t.r esp = s.r esp - BitVec.ofNat 32 (frameSize tbls) ∧
    t.mem = s.mem.write (s.r esp - BitVec.ofNat 32 (frameSize tbls)) (tbls.flatten ++ saveBytes s) ∧
    t.r edi = arg s 0 ∧ t.r esi = arg s 1 ∧ t.r ebp = arg s 2 := by
  obtain ⟨a0, a1, a2⟩ := prologue_args tbls extra hw hpush s
  refine ⟨?_, ?_, a0, a1, a2⟩ <;> rw [prologue_split] <;> repeat rw [Isa.runBlock_append]
  all_goals
    have l0 : ∀ r, r ∉ [eax, ecx, edx] → (isa.runBlock argLoads s).r r = s.r r :=
      fun r hr => r_block _ (by decide) s r hr
    have m0 : (isa.runBlock argLoads s).mem = s.mem := mem_block (by decide) s
    have sb : saveBytes (isa.runBlock argLoads s) = saveBytes s := by
      simp only [saveBytes, l0 edi (by decide), l0 esi (by decide), l0 ebx (by decide), l0 ebp (by decide)]
    have sp0 : (isa.runBlock argLoads s).r esp = s.r esp := l0 esp (by decide)
    generalize isa.runBlock argLoads s = s1 at sb sp0 m0
    have p1 := savePush_pushed s1
    generalize isa.runBlock savePush s1 = s2 at p1
    have p2 := pushTbls_pushed tbls hl (by omega) s2
    generalize isa.runBlock (tbls.reverse.flatMap pushTbl) s2 = s3 at p2
    have hlen := flatten_len tbls hl
    have p := pushed_trans p1 p2 (by simp [saveBytes, hlen]; omega)
    have e3 : (isa.runBlock extra (isa.runBlock argMoves s3)).r esp = s3.r esp := by
      rw [r_block [eax, ecx, edx, ebx] hw _ esp (by decide), r_block [edi, esi, ebp] (by decide) _ esp (by decide)]
    have m3 : (isa.runBlock extra (isa.runBlock argMoves s3)).mem = s3.mem := by
      rw [mem_block hs, mem_block (by decide)]
    have hsz : BitVec.ofNat 32 (tbls.flatten ++ saveBytes s).length = BitVec.ofNat 32 (frameSize tbls) := by
      have : (tbls.flatten ++ saveBytes s).length = frameSize tbls := by
        simp only [List.length_append, hlen, saveBytes, leBytes_length, frameSize]; omega
      rw [this]
  · rw [e3, p.sp, sb, hsz, sp0]
  · rw [m3, p.mem, sb, sp0, m0, hsz]

def calleeSaved (r : Reg) : Bool := 3 ≤ r.val

/-- ebx, esp, ebp, esi, edi. -/
def preserved (s : State) : Reg → BitVec 32 := fun r => if calleeSaved r then s.r r else 0

theorem rd32_of_bytes {m : Mem} {a : BitVec 32} {l : List Byte} {j : Nat} {v : BitVec 32}
    (h : m.read a l.length = l) (hj : j + 4 ≤ l.length) (hl : l.length < 2 ^ 32)
    (hv : (l.drop j).take 4 = leBytes v 4) : rd32 m (a + BitVec.ofNat 32 j) = v := by
  apply rd32_of_read
  rw [Mem.read_sub m a l.length j 4 hj, h, hv]

/-- The epilogue pops the saved registers back and leaves memory alone. -/
theorem epilogue_facts (tbls : List (List Byte)) (hn : tbls.length < 2 ^ 20) (s₀ u : State)
    (hsp : u.r esp = s₀.r esp - BitVec.ofNat 32 (frameSize tbls))
    (hsave : u.mem.read (s₀.r esp - 16) 16 = saveBytes s₀) :
    let v := isa.runBlock (epilogue tbls) u
    preserved v = preserved s₀ ∧ v.mem = u.mem ∧ v.r eax = u.r eax := by
  have hsp' : (isa.runBlock (if tbls.length = 0 then [] else [addi esp (16 * tbls.length)]) u).r esp =
      s₀.r esp - 16 := by
    split
    · rename_i h; simp only [Isa.runBlock, hsp, frameSize, h]; rfl
    · rsimp; simp only [esp, if_true] at hsp ⊢
      rw [hsp]; unfold frameSize; rw [← ofNat_add_ofNat]; bv_omega
  have hm : (isa.runBlock (if tbls.length = 0 then [] else [addi esp (16 * tbls.length)]) u).mem = u.mem := by
    split <;> rfl
  have hr : ∀ r, r ≠ esp → (isa.runBlock (if tbls.length = 0 then [] else [addi esp (16 * tbls.length)]) u).r r = u.r r := by
    intro r hr; split
    · rfl
    · rsimp; simp [hr]
  simp only [epilogue]; rw [Isa.runBlock_append]
  generalize isa.runBlock (if tbls.length = 0 then [] else [addi esp (16 * tbls.length)]) u = w at hsp' hm hr
  have h16 : (saveBytes s₀).length = 16 := by simp [saveBytes]
  have hs : w.mem.read (s₀.r esp - 16) (saveBytes s₀).length = saveBytes s₀ := by rw [h16, hm, hsave]
  have g0 := rd32_of_bytes hs (j := 0) (v := s₀.r edi) (by omega) (by omega) (by simp [saveBytes, leBytes, List.ofFn_succ])
  have g1 := rd32_of_bytes hs (j := 4) (v := s₀.r esi) (by omega) (by omega) (by simp [saveBytes, leBytes, List.ofFn_succ])
  have g2 := rd32_of_bytes hs (j := 8) (v := s₀.r ebx) (by omega) (by omega) (by simp [saveBytes, leBytes, List.ofFn_succ])
  have g3 := rd32_of_bytes hs (j := 12) (v := s₀.r ebp) (by omega) (by omega) (by simp [saveBytes, leBytes, List.ofFn_succ])
  refine ⟨?_, ?_, ?_⟩
  · funext r
    simp only [preserved, calleeSaved]
    by_cases h3 : 3 ≤ r.val
    · simp only [h3, decide_true, if_true]
      simp only [Isa.runBlock, isa_step, step_pop, setR_r, setR_mem]
      have : r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 := by revert h3; revert r; decide
      simp only [esp, edi, esi, ebx, ebp] at hsp' g0 g1 g2 g3 ⊢
      rcases this with rfl | rfl | rfl | rfl | rfl <;>
        simp (config := {decide := true}) only [if_true, if_false, hsp'] <;>
        simp only [add_ofNat_zero] at g0 g1 g2 g3
      · rw [show s₀.r 4 - 16 + 4 + 4 = s₀.r 4 - 16 + BitVec.ofNat 32 8 by bv_omega, g2]
      · bv_omega
      · rw [show s₀.r 4 - 16 + 4 + 4 + 4 = s₀.r 4 - 16 + BitVec.ofNat 32 12 by bv_omega, g3]
      · rw [show s₀.r 4 - 16 + 4 = s₀.r 4 - 16 + BitVec.ofNat 32 4 by bv_omega, g1]
      · exact g0
    · simp [h3]
  · simp only [Isa.runBlock, isa_step, step_pop, setR_mem, hm]
  · simp only [Isa.runBlock, isa_step, step_pop, setR_r]
    simp (config := {decide := true}) only [eax, esp, edi, esi, ebx, ebp, if_false]
    exact hr 0 (by decide)

end VB64.X86_32
