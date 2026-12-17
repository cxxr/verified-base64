import VB64.X86.Safety
import VB64.MemLemmas
import VB64.SpecBlocks
import Std.Tactic.BVDecide

/-! # x86-64: per-instruction lemmas and frame facts shared by the proofs -/

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace VB64.X86
open Instr

/-! ## State updates -/

@[simp] theorem setR_r (s : State) (d r : Reg) (v) : (s.setR d v).r r = if r = d then v else s.r r := rfl
@[simp] theorem setR_x (s : State) (d : Reg) (v) : (s.setR d v).x = s.x := rfl
@[simp] theorem setR_mem (s : State) (d : Reg) (v) : (s.setR d v).mem = s.mem := rfl
@[simp] theorem setX_r (s : State) (d : X) (v) : (s.setX d v).r = s.r := rfl
@[simp] theorem setX_mem (s : State) (d : X) (v) : (s.setX d v).mem = s.mem := rfl
@[simp] theorem setX_x (s : State) (d r : X) (v) : (s.setX d v).x r = if r = d then v else s.x r := rfl
@[simp] theorem withMem_r (s : State) (m : Mem) : ({ s with mem := m } : State).r = s.r := rfl
@[simp] theorem withMem_x (s : State) (m : Mem) : ({ s with mem := m } : State).x = s.x := rfl
@[simp] theorem withMem_mem (s : State) (m : Mem) : ({ s with mem := m } : State).mem = m := rfl

theorem isa_step (i : Instr) (s : State) : isa.step i s = step i s := rfl

/-! ## Per-instruction steps (scalar), as `rfl` lemmas for `simp only` -/

theorem step_mov (s : State) (d r : Reg) : step (.mov d r) s = s.setR d (s.r r) := rfl
theorem step_movi (s : State) (d : Reg) (k) : step (.movi d k) s = s.setR d k := rfl
theorem step_add (s : State) (d r : Reg) : step (.add d r) s = s.setR d (s.r d + s.r r) := rfl
theorem step_sub (s : State) (d r : Reg) : step (.sub d r) s = s.setR d (s.r d - s.r r) := rfl
theorem step_and (s : State) (d r : Reg) : step (.and d r) s = s.setR d (s.r d &&& s.r r) := rfl
theorem step_or (s : State) (d r : Reg) : step (.or d r) s = s.setR d (s.r d ||| s.r r) := rfl
theorem step_xor (s : State) (d r : Reg) : step (.xor d r) s = s.setR d (s.r d ^^^ s.r r) := rfl
theorem step_not (s : State) (d : Reg) : step (.not d) s = s.setR d (~~~(s.r d)) := rfl
theorem step_addi (s : State) (d : Reg) (k : Nat) : step (.addi d k) s = s.setR d (s.r d + BitVec.ofNat 64 k) := rfl
theorem step_subi (s : State) (d : Reg) (k : Nat) : step (.subi d k) s = s.setR d (s.r d - BitVec.ofNat 64 k) := rfl
theorem step_andi (s : State) (d : Reg) (k : Nat) : step (.andi d k) s = s.setR d (s.r d &&& BitVec.ofNat 64 k) := rfl
theorem step_shli (s : State) (d : Reg) (k : Nat) : step (.shli d k) s = s.setR d (s.r d <<< k) := rfl
theorem step_shri (s : State) (d : Reg) (k : Nat) : step (.shri d k) s = s.setR d (s.r d >>> k) := rfl
theorem step_sari (s : State) (d : Reg) (k : Nat) : step (.sari d k) s = s.setR d ((s.r d).sshiftRight k) := rfl
theorem step_ldb (s : State) (d b : Reg) (off : Nat) :
    step (.ldb d b off) s = s.setR d ((s.mem (s.r b + BitVec.ofNat 64 off)).zeroExtend 64) := rfl
theorem step_stb (s : State) (b : Reg) (off : Nat) (r : Reg) :
    step (.stb b off r) s = { s with mem := s.mem.write (s.r b + BitVec.ofNat 64 off) (leBytes (s.r r) 1) } := rfl
theorem step_movq (s : State) (d : X) (r : Reg) :
    step (.movq d r) s = s.setX d (fun i => if i.val < 8 then (s.r r).extractLsb' (8 * i.val) 8 else 0) := rfl
theorem step_xconst (s : State) (d : X) (l) : step (.xconst d l) s = s.setX d (vecOf l) := rfl
theorem step_movdqa (s : State) (d r : X) : step (.movdqa d r) s = s.setX d (s.x r) := rfl
theorem step_por (s : State) (d r : X) : step (.por d r) s = s.setX d (lane (· ||| ·) (s.x d) (s.x r)) := rfl
theorem step_pxor (s : State) (d r : X) : step (.pxor d r) s = s.setX d (lane (· ^^^ ·) (s.x d) (s.x r)) := rfl

macro "rsimp" : tactic => `(tactic|
  simp only [Isa.runBlock, isa_step, step_mov, step_movi, step_add, step_sub, step_and, step_or, step_xor,
    step_not, step_addi, step_subi, step_andi, step_shli, step_shri, step_sari, step_ldb, step_stb, step_movq,
    step_xconst, step_movdqa, step_por, step_pxor, setR_r, setR_x, setR_mem, setX_r, setX_mem, setX_x,
    withMem_r, withMem_x, withMem_mem, List.cons_append, List.nil_append])

/-! ## Frame facts by decidable checks -/

def writesX : Instr → Option X
  | .movq d _ | .xconst d _ | .movdqa d _ | .loadu d _ _ | .pshufb d _ | .pand d _ | .por d _
  | .pxor d _ | .paddb d _ | .psubb d _ | .psubusb d _ | .pcmpeqb d _ | .pcmpgtb d _
  | .pmulhuw d _ | .pmullw d _ | .pmaddubsw d _ | .pmaddwd d _ | .psrld d _ | .psrldq d _
  | .v256 _ d _ | .vconst d _ | .vloadx d _ _ | .vextract d _ => some d
  | _ => none

def noStore : Instr → Bool
  | .stb .. | .storeu .. | .storeq .. | .stored .. | .vstore .. | .vstoreq .. | .vstored2 .. => false
  | _ => true

theorem step_x_frame (i : Instr) (s : State) (r : X) (h : writesX i ≠ some r) :
    (step i s).x r = s.x r := by
  cases i <;> simp only [step] <;> (try rfl) <;>
    (simp only [writesX, ne_eq, Option.some.injEq] at h; simp [Ne.symm h])

theorem step_mem_frame (i : Instr) (h : noStore i = true) (s : State) : (step i s).mem = s.mem := by
  cases i <;> simp_all [noStore, step]

def rIn (ws : List Reg) (i : Instr) : Bool :=
  match writesR i with | some d => ws.contains d | none => true

def xIn (ws : List X) (i : Instr) : Bool :=
  match writesX i with | some d => ws.contains d | none => true

theorem r_block (ws : List Reg) {is : List Instr} (h : is.all (rIn ws) = true) (s : State)
    (r : Reg) (hr : r ∉ ws) : (isa.runBlock is s).r r = s.r r := by
  have := isa.runBlock_preserves (fun s => fun r => if r ∈ ws then 0 else s.r r) (rIn ws)
    (fun i hi s => by
      funext r; split
      · rfl
      · apply step_r_frame; intro hw; simp [rIn, hw] at hi; contradiction) is h s
  have := congrFun this r; simpa [hr] using this

theorem x_block (ws : List X) {is : List Instr} (h : is.all (xIn ws) = true) (s : State)
    (r : X) (hr : r ∉ ws) : (isa.runBlock is s).x r = s.x r := by
  have := isa.runBlock_preserves (fun s => fun r => if r ∈ ws then (fun _ => 0) else s.x r) (xIn ws)
    (fun i hi s => by
      funext r; split
      · rfl
      · apply step_x_frame; intro hw; simp [xIn, hw] at hi; contradiction) is h s
  have := congrFun this r; simpa [hr] using this

theorem x_block_all {is : List Instr} (h : is.all (xIn []) = true) (s : State) :
    (isa.runBlock is s).x = s.x := by
  funext r; exact x_block [] h s r (by simp)

theorem mem_block {is : List Instr} (h : is.all noStore = true) (s : State) :
    (isa.runBlock is s).mem = s.mem :=
  isa.runBlock_preserves (fun s => s.mem) noStore (fun i hi s => step_mem_frame i hi s) is h s

theorem not_mem_sub {α} {r : α} {a b : List α} (h : r ∉ a) (hs : ∀ x ∈ b, x ∈ a) : r ∉ b :=
  fun hb => h (hs r hb)

/-! ## Arithmetic and memory helpers -/

theorem ofNat_add_ofNat (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp

theorem ofNat_sub_ofNat (a b : Nat) (h : b ≤ a) (_ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega

theorem Mem.write_nil (m : Mem) (a : BitVec 64) : m.write a [] = m := by
  funext x; simp [Mem.write]

theorem Mem.read_getD (m : Mem) (a : BitVec 64) (n i : Nat) (h : i < n) :
    (m.read a n).getD i 0 = m (a + BitVec.ofNat 64 i) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega)]; simp

@[simp] theorem leBytes_length {w : Nat} (v : BitVec w) (n : Nat) : (leBytes v n).length = n := by
  simp [leBytes]

theorem leBytes_one {w : Nat} (v : BitVec w) : leBytes v 1 = [v.extractLsb' 0 8] := by
  simp [leBytes]

/-- Consecutive writes of single bytes. -/
theorem write_bytes (m : Mem) (a : BitVec 64) (l : List Byte) (b : Byte) (h : l.length + 1 < 2 ^ 64) :
    (m.write a l).write (a + BitVec.ofNat 64 l.length) [b] = m.write a (l ++ [b]) :=
  Mem.write_append m a l [b] h

theorem write_snoc (m : Mem) (a : BitVec 64) (l : List Byte) (b : Byte) (k : Nat) (hk : k = l.length)
    (h : l.length + 1 < 2 ^ 64) :
    (m.write a l).write (a + BitVec.ofNat 64 k) [b] = m.write a (l ++ [b]) := by
  subst hk; exact Mem.write_append m a l [b] h

theorem write2 (m : Mem) (a : BitVec 64) (b0 b1 : Byte) :
    (m.write a [b0]).write (a + BitVec.ofNat 64 1) [b1] = m.write a [b0, b1] :=
  write_bytes m a [b0] b1 (by simp)

theorem write3 (m : Mem) (a : BitVec 64) (b0 b1 b2 : Byte) :
    ((m.write a [b0]).write (a + BitVec.ofNat 64 1) [b1]).write (a + BitVec.ofNat 64 2) [b2] =
      m.write a [b0, b1, b2] := by
  rw [write2]; exact write_bytes m a [b0, b1] b2 (by simp)

theorem write4 (m : Mem) (a : BitVec 64) (b0 b1 b2 b3 : Byte) :
    (((m.write a [b0]).write (a + BitVec.ofNat 64 1) [b1]).write (a + BitVec.ofNat 64 2) [b2]).write
      (a + BitVec.ofNat 64 3) [b3] =
      m.write a [b0, b1, b2, b3] := by
  rw [write3]; exact write_bytes m a [b0, b1, b2] b3 (by simp)

theorem add_ofNat_zero (a : BitVec 64) : a + BitVec.ofNat 64 0 = a := by simp

theorem test_geu {s : State} {r : Reg} {k m : Nat} (hk : k < 2 ^ 64) (hm : m < 2 ^ 64)
    (h : s.r r = BitVec.ofNat 64 m) : isa.test (.geu r k) s = decide (k ≤ m) := by
  simp [isa, test, h, BitVec.le_def, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hm]

theorem test_eqi {s : State} {r : Reg} {k m : Nat} (hk : k < 2 ^ 64) (hm : m < 2 ^ 64)
    (h : s.r r = BitVec.ofNat 64 m) : isa.test (.eqi r k) s = decide (m = k) := by
  simp only [isa, test, h]
  by_cases e : m = k
  · subst e; simp
  · have : BitVec.ofNat 64 m ≠ BitVec.ofNat 64 k := fun h' => e (by
      have := congrArg BitVec.toNat h'; simpa [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hm] using this)
    simp [e, this]

theorem test_aligned4 {s : State} {r : Reg} {m : Nat} (hm : m < 2 ^ 64) (h : s.r r = BitVec.ofNat 64 m) :
    isa.test (.aligned4 r) s = decide (m % 4 = 0) := by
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

end VB64.X86
