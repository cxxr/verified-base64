import VB64.Wasm.Safety
import VB64.Arm32.Lemmas
import VB64.SpecBlocks
import Std.Tactic.BVDecide

/-! # WebAssembly: step and frame lemmas shared by the encode and decode proofs -/

set_option linter.all false

namespace VB64.Wasm
open Instr
open Arm32 (Mem32.read_length Mem32.read_getD)

@[simp] theorem setR_r (s : State) (d : Reg) (x) (r : Reg) : (s.setR d x).r r = if r = d then x else s.r r := rfl
@[simp] theorem setR_v (s : State) (d : Reg) (x) : (s.setR d x).v = s.v := rfl
@[simp] theorem setR_mem (s : State) (d : Reg) (x) : (s.setR d x).mem = s.mem := rfl
@[simp] theorem setV_v (s : State) (d : VReg) (x) (r : VReg) : (s.setV d x).v r = if r = d then x else s.v r := rfl
@[simp] theorem setV_r (s : State) (d : VReg) (x) : (s.setV d x).r = s.r := rfl
@[simp] theorem setV_mem (s : State) (d : VReg) (x) : (s.setV d x).mem = s.mem := rfl
@[simp] theorem store_r (s : State) (b : Reg) (off : Nat) (l) : (s.store b off l).r = s.r := rfl
@[simp] theorem store_v (s : State) (b : Reg) (off : Nat) (l) : (s.store b off l).v = s.v := rfl
@[simp] theorem store_mem (s : State) (b : Reg) (off : Nat) (l) :
    (s.store b off l).mem = s.mem.write (s.r b + BitVec.ofNat 32 off) l := rfl

theorem lane_apply (f : Byte → Byte → Byte) (a b : V) (i : Fin 16) : lane f a b i = f (a i) (b i) := rfl

/-- Run a concrete block. -/
macro "run" : tactic => `(tactic|
  simp (config := {decide := true}) only [Isa.runBlock, isa, step, setR_r, setR_v, setR_mem, setV_v, setV_r,
    setV_mem, store_r, store_v, store_mem, ea, List.cons_append, List.nil_append, if_true, if_false])

/-! ## Frame facts for blocks, by decidable checks -/

def writesR : Instr → Option Reg
  | .mov d _ | .movi d _ | .addi d _ _ | .subi d _ _ | .andi d _ _ | .ori d _ _ | .add d _ _ | .sub d _ _
  | .and d _ _ | .or d _ _ | .shli d _ _ | .shri d _ _ | .eqi d _ _ | .nez d _ | .ldb d _ _ | .ld32 d _ _
  | .vext d _ | .vany d _ => some d
  | _ => none
def writesV : Instr → Option VReg
  | .vconst d _ | .vload d _ _ | .swizzle d _ _ | .vand d _ _ | .vor d _ _ | .vadd d _ _ | .vsubs d _ _
  | .veq d _ _ | .vlt d _ _ | .vshr d _ _ | .wshl d _ _ | .wshr d _ _ | .vins d _ _ => some d
  | _ => none
def noStore : Instr → Bool
  | .stb .. | .st16 .. | .st32 .. | .vstore .. | .vstore64 .. | .vstore32 .. => false
  | _ => true

theorem step_r_frame (i : Instr) (s : State) (r : Reg) (h : writesR i ≠ some r) : (step i s).r r = s.r r := by
  cases i <;> simp only [step] <;> (try rfl) <;>
    (simp only [writesR, ne_eq, Option.some.injEq] at h; simp [State.setR, Ne.symm h])
theorem step_v_frame (i : Instr) (s : State) (r : VReg) (h : writesV i ≠ some r) : (step i s).v r = s.v r := by
  cases i <;> simp only [step] <;> (try rfl) <;>
    (simp only [writesV, ne_eq, Option.some.injEq] at h; simp [State.setV, Ne.symm h])

def rIn (ws : List Reg) (i : Instr) : Bool := match writesR i with | some d => ws.contains d | none => true
def vIn (ws : List VReg) (i : Instr) : Bool := match writesV i with | some d => ws.contains d | none => true

theorem r_block (ws : List Reg) {is : List Instr} (h : is.all (rIn ws) = true) (s : State)
    (r : Reg) (hr : r ∉ ws) : (isa.runBlock is s).r r = s.r r := by
  have := isa.runBlock_preserves (fun s => fun r => if r ∈ ws then 0 else s.r r) (rIn ws)
    (fun i hi s => by
      funext r; split
      · rfl
      · apply step_r_frame; intro hw; simp [rIn, hw] at hi; contradiction) is h s
  have := congrFun this r; simpa [hr] using this
theorem v_block (ws : List VReg) {is : List Instr} (h : is.all (vIn ws) = true) (s : State)
    (r : VReg) (hr : r ∉ ws) : (isa.runBlock is s).v r = s.v r := by
  have := isa.runBlock_preserves (fun s => fun r => if r ∈ ws then (fun _ => 0) else s.v r) (vIn ws)
    (fun i hi s => by
      funext r; split
      · rfl
      · apply step_v_frame; intro hw; simp [vIn, hw] at hi; contradiction) is h s
  have := congrFun this r; simpa [hr] using this
theorem mem_block {is : List Instr} (h : is.all noStore = true) (s : State) : (isa.runBlock is s).mem = s.mem :=
  isa.runBlock_preserves (fun s => s.mem) noStore
    (fun i hi s => by cases i <;> simp_all [noStore, step]) is h s

/-! ## Constant tables and arithmetic -/

theorem vecOf_dwords (d : Nat) (i : Fin 16) :
    vecOf (dwords d) i = BitVec.ofNat 8 ((d >>> (8 * (i.val % 4))) % 256) := by
  simp [vecOf, dwords, bytes16, List.getD_eq_getElem?_getD]
theorem vecOf_splat (b : Nat) (i : Fin 16) : vecOf (splat b) i = BitVec.ofNat 8 b := by
  simp only [vecOf, splat, bytes16, List.map_replicate, List.getD_eq_getElem?_getD]
  rw [List.getElem?_replicate_of_lt (by simp)]; rfl

@[simp] theorem le_length (x : BitVec 32) (n : Nat) : (le x n).length = n := by simp [le]

theorem add_ofNat_zero (a : BitVec 32) : a + BitVec.ofNat 32 0 = a := by simp

theorem test_geu {s : State} {r : Reg} {k m : Nat} (hk : k < 2 ^ 32) (hm : m < 2 ^ 32)
    (h : s.r r = BitVec.ofNat 32 m) : isa.test (.geu r k) s = decide (k ≤ m) := by
  simp [isa, test, h, BitVec.le_def, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hm]

theorem test_eqi {s : State} {r : Reg} {k m : Nat} (hk : k < 2 ^ 32) (hm : m < 2 ^ 32)
    (h : s.r r = BitVec.ofNat 32 m) : isa.test (.eqi r k) s = decide (m = k) := by
  simp only [isa, test, h]
  by_cases e : m = k
  · subst e; simp
  · have : BitVec.ofNat 32 m ≠ BitVec.ofNat 32 k := fun h' => e (by
      have := congrArg BitVec.toNat h'; simpa [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hm] using this)
    simp [e, this]

theorem test_aligned4 {s : State} {r : Reg} {m : Nat} (hm : m < 2 ^ 32) (h : s.r r = BitVec.ofNat 32 m) :
    isa.test (.aligned4 r) s = decide (m % 4 = 0) := by
  have := Arm32.test_aligned4 (s := { r := fun i => s.r i, d := fun _ _ => 0, mem := s.mem }) (r := r) hm h
  exact this

end VB64.Wasm
