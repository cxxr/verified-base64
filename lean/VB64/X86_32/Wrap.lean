import VB64.X86_32.Frame

/-! # i686: prologue, body and epilogue put together

Every i686 function is `prologue ++ extra`, then a body, then
`retLen ++ post ++ epilogue`. This file proves once that, as long as the
body keeps esp and leaves the saved registers and the argument slots alone,
the function restores the callee-saved registers and its return value is
what `post` computes from `edi - dst`. -/

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace VB64.X86_32
open Instr

/-- The frame below esp and the argument slots above it do not wrap. -/
structure StackOk (tbls : List (List Byte)) (s : State) : Prop where
  lo : frameSize tbls ≤ (s.r esp).toNat
  hi : (s.r esp).toNat + 16 < 2 ^ 32

def framed (tbls : List (List Byte)) (extra post : List Instr) (main : P) : P :=
  .seq (.block (prologue tbls ++ extra)) (.seq main (.block (retLen tbls ++ post ++ epilogue tbls)))

/-- The state `retLen` leaves: eax = edi - a, ecx = a. -/
def retState (u : State) (a : BitVec 32) : State :=
  ((u.setR eax (u.r edi)).setR ecx a).setR eax (u.r edi - a)

theorem retLen_run (tbls : List (List Byte)) (u : State) :
    isa.runBlock (retLen tbls) u = retState u (rd32 u.mem (u.r esp + BitVec.ofNat 32 (frameSize tbls + 4))) := by
  simp only [retLen, retState]; rsimp; simp [eax, ecx, edi, esp, ea]

theorem saved_read (tbls : List (List Byte)) (hl : ∀ l ∈ tbls, l.length = 16) (hn : tbls.length < 2 ^ 20)
    (s : State) (hk : StackOk tbls s) :
    (s.mem.write (s.r esp - BitVec.ofNat 32 (frameSize tbls)) (tbls.flatten ++ saveBytes s)).read
      (s.r esp - 16) 16 = saveBytes s := by
  have hlen := flatten_len tbls hl
  have hsb : (saveBytes s).length = 16 := by simp [saveBytes]
  have hF := hk.lo
  rw [Mem.read_write_inside _ _ _ _ _ tbls.flatten.length]
  · rw [List.drop_left, List.take_of_length_le (by omega)]
  · simp [hsb]
  · rw [hlen]; unfold frameSize at hF ⊢
    have : (16 : BitVec 32) = BitVec.ofNat 32 16 := rfl
    rw [this]; apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_sub, BitVec.toNat_add]; omega
  · simp [hsb, hlen]; unfold frameSize at hF; omega

theorem args_read (tbls : List (List Byte)) (hl : ∀ l ∈ tbls, l.length = 16)
    (s : State) (hk : StackOk tbls s) :
    (s.mem.write (s.r esp - BitVec.ofNat 32 (frameSize tbls)) (tbls.flatten ++ saveBytes s)).read
      (s.r esp + BitVec.ofNat 32 4) 4 = s.mem.read (s.r esp + BitVec.ofNat 32 4) 4 := by
  have hlen := flatten_len tbls hl
  have hsb : (saveBytes s).length = 16 := by simp [saveBytes]
  have hF := hk.lo; have hH := hk.hi
  have hlo : (s.r esp - BitVec.ofNat 32 (frameSize tbls)).toNat = (s.r esp).toNat - frameSize tbls := by
    rw [BitVec.toNat_sub]; simp; unfold frameSize at hF ⊢; omega
  have h4 : (s.r esp + BitVec.ofNat 32 4).toNat = (s.r esp).toNat + 4 := toNat_add_of_lt (by omega)
  rw [Mem.read_write_disjoint] <;> simp only [List.length_append, hsb, hlen, hlo, h4, frameSize] at * <;> omega

/-- What a framed function guarantees, given what its body guarantees. -/
theorem framed_correct (tbls : List (List Byte)) (extra post : List Instr) (main : P)
    (hl : ∀ l ∈ tbls, l.length = 16) (hn : tbls.length < 2 ^ 20)
    (hw : extra.all (rIn [eax, ecx, edx, ebx]) = true) (hs : extra.all noStore = true)
    (hpush : (tbls.reverse.flatMap pushTbl).all (rIn [esp]) = true)
    (hpw : post.all (rIn [eax, ecx, edx, ebx]) = true) (hps : post.all noStore = true)
    (s : State) (hk : StackOk tbls s) (R : State → Prop)
    (hmain : isa.Terminates main (isa.runBlock (prologue tbls ++ extra) s) R)
    (hR : ∀ u, R u → u.r esp = s.r esp - BitVec.ofNat 32 (frameSize tbls) ∧
      u.mem.read (s.r esp - 16) 32 = (isa.runBlock (prologue tbls ++ extra) s).mem.read (s.r esp - 16) 32) :
    isa.Terminates (framed tbls extra post main) s (fun v =>
      preserved v = preserved s ∧
      ∃ u, R u ∧ v.mem = u.mem ∧ v.r eax = (isa.runBlock post (retState u (arg s 0))).r eax) := by
  obtain ⟨p0, p1, -, -, -⟩ := prologue_facts tbls extra hl hn hw hs hpush s
  apply Isa.seq_rule (fun t => t = isa.runBlock (prologue tbls ++ extra) s) (Isa.block_rule rfl)
  rintro t rfl
  apply Isa.seq_rule R hmain
  intro u hu
  obtain ⟨usp, umem⟩ := hR u hu
  apply Isa.block_rule
  have r32 := fun j k (h : j + k ≤ 32) => (Mem.read_sub u.mem (s.r esp - 16) 32 j k h).trans
    ((congrArg (fun l => (l.drop j).take k) umem).trans (Mem.read_sub _ (s.r esp - 16) 32 j k h).symm)
  have hA : rd32 u.mem (u.r esp + BitVec.ofNat 32 (frameSize tbls + 4)) = arg s 0 := by
    have e : u.r esp + BitVec.ofNat 32 (frameSize tbls + 4) = s.r esp - 16 + BitVec.ofNat 32 20 := by
      rw [usp]; have hF := hk.lo; have hH := hk.hi
      have : (16 : BitVec 32) = BitVec.ofNat 32 16 := rfl
      rw [this]; unfold frameSize at hF ⊢; apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_sub, BitVec.toNat_add]; omega
    have e2 : s.r esp - 16 + BitVec.ofNat 32 20 = s.r esp + BitVec.ofNat 32 4 := by
      have : (16 : BitVec 32) = BitVec.ofNat 32 16 := rfl
      rw [this]; bv_omega
    have hr := r32 20 4 (by omega)
    rw [e2, p1, args_read tbls hl s hk] at hr
    unfold arg; simp only [Nat.mul_zero, Nat.zero_add]; rw [e, e2]
    exact rd32_congr hr
  rw [Isa.runBlock_append, Isa.runBlock_append, retLen_run, hA]
  have pr : ∀ r, r ∉ [eax, ecx, edx, ebx] →
      (isa.runBlock post (retState u (arg s 0))).r r = u.r r := by
    intro r hr
    rw [r_block _ hpw _ r hr]
    simp only [retState]; rsimp
    simp only [List.mem_cons, not_or, eax, ecx, edx, ebx, List.not_mem_nil] at hr ⊢
    simp [hr.1, hr.2.1]
  have pm : (isa.runBlock post (retState u (arg s 0))).mem = u.mem := by
    rw [mem_block hps]; rfl
  generalize hw' : isa.runBlock post (retState u (arg s 0)) = w at pr pm
  have wsp : w.r esp = s.r esp - BitVec.ofNat 32 (frameSize tbls) := by rw [pr esp (by decide), usp]
  have wsave : w.mem.read (s.r esp - 16) 16 = saveBytes s := by
    rw [pm, Mem.read_take _ _ 32 16 (by omega), umem, ← Mem.read_take _ _ 32 16 (by omega), p1,
      saved_read tbls hl hn s hk]
  obtain ⟨e1, e2, e3⟩ := epilogue_facts tbls hn s w wsp wsave
  exact ⟨e1, u, hu, e2.trans pm, e3.trans (by rw [hw'])⟩

end VB64.X86_32
