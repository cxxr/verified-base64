import VB64.Arm32.Safety
import VB64.Arm32.MemLemmas
import VB64.SpecBlocks
import Std.Tactic.BVDecide

/-! # ARMv7: step and frame lemmas shared by the encode and decode proofs -/

set_option linter.unusedSimpArgs false

namespace VB64.Arm32
open Instr

@[simp] theorem setR_r_self (s : State) (d : CReg) (val) : (s.setR d val).r d = val := by
  simp [State.setR]
@[simp] theorem setR_mem (s : State) (d : CReg) (val) : (s.setR d val).mem = s.mem := rfl
@[simp] theorem setD_mem (s : State) (d : DReg) (val) : (s.setD d val).mem = s.mem := rfl
@[simp] theorem setD_d_self (s : State) (d : DReg) (val) : (s.setD d val).d d = val := by
  simp [State.setD]
@[simp] theorem setDs_mem (s : State) (t : DReg) (vs : List D) : (s.setDs t vs).mem = s.mem := by
  induction vs generalizing s t with
  | nil => rfl
  | cons v vs ih => simp [State.setDs, ih]

theorem isa_step (i : Instr) (s : State) : isa.step i s = step i s := rfl

/-! ## Frame facts for blocks, by decidable checks -/

def noStore : Instr → Bool
  | .vst .. | .vstl .. => false
  | _ => true

theorem noStore_sound : ∀ i, noStore i = true → ∀ s, (step i s).mem = s.mem := by
  intro i hi s; cases i <;> simp_all [noStore, step, ldN, ldL]

theorem mem_block {is : List Instr} (h : is.all noStore = true) (s : State) :
    (isa.runBlock is s).mem = s.mem :=
  isa.runBlock_preserves (fun s => s.mem) noStore noStore_sound is h s

def keepsR (r : CReg) (i : Instr) : Bool := !(writesR i).contains r

theorem r_block (r : CReg) {is : List Instr} (h : is.all (keepsR r) = true) (s : State) :
    (isa.runBlock is s).r r = s.r r :=
  isa.runBlock_preserves (fun s => s.r r) (keepsR r)
    (fun i hi s => step_r_frame i s r (by simpa [keepsR] using hi)) is h s

def noR (i : Instr) : Bool := (writesR i).isEmpty

theorem rs_block {is : List Instr} (h : is.all noR = true) (s : State) : (isa.runBlock is s).r = s.r :=
  isa.runBlock_preserves (fun s => s.r) noR
    (fun i hi s => by
      funext r; apply step_r_frame; simp only [noR, List.isEmpty_iff] at hi; simp [hi]) is h s

/-- Every NEON register written lies in `ws`. -/
def writesDIn (ws : List DReg) (i : Instr) : Bool :=
  match writesD i with
  | some (t, k) => (List.range k).all fun j => ws.contains (dAdd t j)
  | none => true

theorem d_block_set (ws : List DReg) {is : List Instr} (h : is.all (writesDIn ws) = true) (s : State)
    (r : DReg) (hr : r ∉ ws) : (isa.runBlock is s).d r = s.d r := by
  have := isa.runBlock_preserves (fun s => fun r => if r ∈ ws then (fun _ => 0) else s.d r) (writesDIn ws)
    (fun i hi s => by
      funext r; split
      · rfl
      · rename_i hr
        apply step_d_frame; intro t k hw j hj heq
        simp only [writesDIn, hw, List.all_eq_true, List.mem_range] at hi
        have := hi j hj; rw [heq] at this; simp at this; contradiction) is h s
  have := congrFun this r; simpa [hr] using this

def noD (i : Instr) : Bool := writesD i == none

theorem ds_block {is : List Instr} (h : is.all noD = true) (s : State) : (isa.runBlock is s).d = s.d :=
  isa.runBlock_preserves (fun s => s.d) noD
    (fun i hi s => by
      funext r; apply step_d_frame; intro t k hw; simp [noD, hw] at hi) is h s

/-! ## Arithmetic -/

theorem ofNat_add_ofNat32 (a b : Nat) :
    BitVec.ofNat 32 a + BitVec.ofNat 32 b = BitVec.ofNat 32 (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp

theorem ofNat_sub_ofNat32 (a b : Nat) (h : b ≤ a) (_ha : a < 2 ^ 32) :
    BitVec.ofNat 32 a - BitVec.ofNat 32 b = BitVec.ofNat 32 (a - b) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega

theorem test_geu {s : State} {r : CReg} {k m : Nat} (hk : k < 2 ^ 32) (hm : m < 2 ^ 32)
    (h : s.r r = BitVec.ofNat 32 m) : isa.test (.geu r k) s = decide (k ≤ m) := by
  simp [isa, test, h, BitVec.le_def, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hm]

theorem test_eqi {s : State} {r : CReg} {k m : Nat} (hk : k < 2 ^ 32) (hm : m < 2 ^ 32)
    (h : s.r r = BitVec.ofNat 32 m) : isa.test (.eqi r k) s = decide (m = k) := by
  simp only [isa, test, h]
  by_cases e : m = k
  · subst e; simp
  · have : BitVec.ofNat 32 m ≠ BitVec.ofNat 32 k := fun h' => e (by
      have := congrArg BitVec.toNat h'; simpa [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hm] using this)
    simp [e, this]

theorem test_aligned4 {s : State} {r : CReg} {m : Nat} (hm : m < 2 ^ 32) (h : s.r r = BitVec.ofNat 32 m) :
    isa.test (.aligned4 r) s = decide (m % 4 = 0) := by
  simp only [isa, test, h]
  have : BitVec.ofNat 32 m &&& 3 = BitVec.ofNat 32 (m % 4) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_and, Nat.mod_eq_of_lt hm]
    rw [show (3 : Nat) = 2 ^ 2 - 1 by rfl, Nat.and_two_pow_sub_one_eq_mod]; omega
  rw [this]
  by_cases e : m % 4 = 0
  · simp [e]
  · have : BitVec.ofNat 32 (m % 4) ≠ 0 := fun h' => e (by
      have := congrArg BitVec.toNat h'; simp at this; omega)
    simp only [e, decide_false]; simpa using this

end VB64.Arm32
