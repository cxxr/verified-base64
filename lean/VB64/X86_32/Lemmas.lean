import VB64.X86_32.Code
import VB64.SpecBlocks
import VB64.X86.Vec
import Std.Tactic.BVDecide

/-! # i686: per-instruction lemmas and frame facts shared by the proofs -/

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace VB64.X86_32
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

/-! ## Per-instruction steps, as `rfl` lemmas for `simp only` -/

theorem step_mov (s : State) (d r : Reg) : step (.mov d r) s = s.setR d (s.r r) := rfl
theorem step_movi (s : State) (d : Reg) (k) : step (.movi d k) s = s.setR d k := rfl
theorem step_add (s : State) (d r : Reg) : step (.add d r) s = s.setR d (s.r d + s.r r) := rfl
theorem step_sub (s : State) (d r : Reg) : step (.sub d r) s = s.setR d (s.r d - s.r r) := rfl
theorem step_and (s : State) (d r : Reg) : step (.and d r) s = s.setR d (s.r d &&& s.r r) := rfl
theorem step_or (s : State) (d r : Reg) : step (.or d r) s = s.setR d (s.r d ||| s.r r) := rfl
theorem step_xor (s : State) (d r : Reg) : step (.xor d r) s = s.setR d (s.r d ^^^ s.r r) := rfl
theorem step_not (s : State) (d : Reg) : step (.not d) s = s.setR d (~~~(s.r d)) := rfl
theorem step_neg (s : State) (d : Reg) : step (.neg d) s = s.setR d (0 - s.r d) := rfl
theorem step_addi (s : State) (d : Reg) (k : Nat) : step (.addi d k) s = s.setR d (s.r d + BitVec.ofNat 32 k) := rfl
theorem step_subi (s : State) (d : Reg) (k : Nat) : step (.subi d k) s = s.setR d (s.r d - BitVec.ofNat 32 k) := rfl
theorem step_andi (s : State) (d : Reg) (k : Nat) : step (.andi d k) s = s.setR d (s.r d &&& BitVec.ofNat 32 k) := rfl
theorem step_shli (s : State) (d : Reg) (k : Nat) : step (.shli d k) s = s.setR d (s.r d <<< k) := rfl
theorem step_shri (s : State) (d : Reg) (k : Nat) : step (.shri d k) s = s.setR d (s.r d >>> k) := rfl
theorem step_sari (s : State) (d : Reg) (k : Nat) : step (.sari d k) s = s.setR d ((s.r d).sshiftRight k) := rfl
theorem step_ldb (s : State) (d b : Reg) (off : Nat) :
    step (.ldb d b off) s = s.setR d ((s.mem (s.r b + BitVec.ofNat 32 off)).zeroExtend 32) := rfl
theorem step_stb (s : State) (b : Reg) (off : Nat) (r : Reg) :
    step (.stb b off r) s = { s with mem := s.mem.write (s.r b + BitVec.ofNat 32 off) (leBytes (s.r r) 1) } := rfl
theorem step_ld32 (s : State) (d b : Reg) (off : Nat) :
    step (.ld32 d b off) s = s.setR d (rd32 s.mem (s.r b + BitVec.ofNat 32 off)) := rfl
theorem step_push (s : State) (r : Reg) :
    step (.push r) s = { (s.setR esp (s.r esp - 4)) with mem := s.mem.write (s.r esp - 4) (leBytes (s.r r) 4) } := rfl
theorem step_pushi (s : State) (k : BitVec 32) :
    step (.pushi k) s = { (s.setR esp (s.r esp - 4)) with mem := s.mem.write (s.r esp - 4) (leBytes k 4) } := rfl
theorem step_pop (s : State) (d : Reg) :
    step (.pop d) s = (s.setR esp (s.r esp + 4)).setR d (rd32 s.mem (s.r esp)) := rfl
theorem step_movdqa (s : State) (d r : X) : step (.movdqa d r) s = s.setX d (s.x r) := rfl
theorem step_por (s : State) (d r : X) : step (.por d r) s = s.setX d (lane (· ||| ·) (s.x d) (s.x r)) := rfl
theorem step_pxor (s : State) (d r : X) : step (.pxor d r) s = s.setX d (lane (· ^^^ ·) (s.x d) (s.x r)) := rfl

macro "rsimp" : tactic => `(tactic|
  simp only [Isa.runBlock, isa_step, step_mov, step_movi, step_add, step_sub, step_and, step_or, step_xor,
    step_not, step_neg, step_addi, step_subi, step_andi, step_shli, step_shri, step_sari, step_ldb, step_stb,
    step_ld32, step_movdqa, step_por, step_pxor, setR_r, setR_x, setR_mem, setX_r, setX_mem, setX_x,
    withMem_r, withMem_x, withMem_mem, List.cons_append, List.nil_append])

/-! ## Frame facts by decidable checks -/

def writesR : Instr → List Reg
  | .mov d _ | .movi d _ | .add d _ | .sub d _ | .and d _ | .or d _ | .xor d _ | .not d | .neg d
  | .addi d _ | .subi d _ | .andi d _ | .shli d _ | .shri d _ | .sari d _ | .ldb d _ _ | .ld32 d _ _
  | .pmovmskb d _ => [d]
  | .push _ | .pushi _ => [esp]
  | .pop d => [esp, d]
  | _ => []

def writesX : Instr → Option X
  | .movdqa d _ | .loadu d _ _ | .pshufb d _ | .pand d _ | .por d _
  | .pxor d _ | .paddb d _ | .psubusb d _ | .pcmpeqb d _ | .pcmpgtb d _
  | .pmulhuw d _ | .pmullw d _ | .pmaddubsw d _ | .pmaddwd d _ | .psrld d _ | .psrldq d _ => some d
  | _ => none

def noStore : Instr → Bool
  | .stb .. | .storeu .. | .storeq .. | .stored .. | .push .. | .pushi .. => false
  | _ => true

theorem step_r_frame (i : Instr) (s : State) (r : Reg) (h : r ∉ writesR i) :
    (step i s).r r = s.r r := by
  cases i <;> simp only [step, writesR, List.mem_cons, List.not_mem_nil, or_false, not_or] at h ⊢ <;>
    (try rfl) <;> simp [State.setR, h]

theorem step_x_frame (i : Instr) (s : State) (r : X) (h : writesX i ≠ some r) :
    (step i s).x r = s.x r := by
  cases i <;> simp only [step] <;> (try rfl) <;>
    (simp only [writesX, ne_eq, Option.some.injEq] at h; simp [State.setX, Ne.symm h])

theorem step_mem_frame (i : Instr) (h : noStore i = true) (s : State) : (step i s).mem = s.mem := by
  cases i <;> simp_all [noStore, step, State.setR, State.setX]

def rIn (ws : List Reg) (i : Instr) : Bool := (writesR i).all (ws.contains ·)

def xIn (ws : List X) (i : Instr) : Bool :=
  match writesX i with | some d => ws.contains d | none => true

theorem r_block (ws : List Reg) {is : List Instr} (h : is.all (rIn ws) = true) (s : State)
    (r : Reg) (hr : r ∉ ws) : (isa.runBlock is s).r r = s.r r := by
  have := isa.runBlock_preserves (fun s => fun r => if r ∈ ws then 0 else s.r r) (rIn ws)
    (fun i hi s => by
      funext r; split
      · rfl
      · rename_i hr
        apply step_r_frame; intro hw
        simp only [rIn, List.all_eq_true] at hi
        have := hi r hw; simp at this; contradiction) is h s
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

/-! ## Arithmetic and memory helpers -/

theorem ofNat_add_ofNat (a b : Nat) :
    BitVec.ofNat 32 a + BitVec.ofNat 32 b = BitVec.ofNat 32 (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp

theorem ofNat_sub_ofNat (a b : Nat) (h : b ≤ a) (_ha : a < 2 ^ 32) :
    BitVec.ofNat 32 a - BitVec.ofNat 32 b = BitVec.ofNat 32 (a - b) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega

theorem leBytes_one {w : Nat} (v : BitVec w) : leBytes v 1 = [v.extractLsb' 0 8] := by
  simp [leBytes]

theorem write_bytes (m : Mem) (a : BitVec 32) (l : List Byte) (b : Byte) (h : l.length + 1 < 2 ^ 32) :
    (m.write a l).write (a + BitVec.ofNat 32 l.length) [b] = m.write a (l ++ [b]) :=
  Mem.write_append m a l [b] h

theorem write_snoc (m : Mem) (a : BitVec 32) (l : List Byte) (b : Byte) (k : Nat) (hk : k = l.length)
    (h : l.length + 1 < 2 ^ 32) :
    (m.write a l).write (a + BitVec.ofNat 32 k) [b] = m.write a (l ++ [b]) := by
  subst hk; exact Mem.write_append m a l [b] h

theorem write2 (m : Mem) (a : BitVec 32) (b0 b1 : Byte) :
    (m.write a [b0]).write (a + BitVec.ofNat 32 1) [b1] = m.write a [b0, b1] :=
  write_bytes m a [b0] b1 (by simp)

theorem write3 (m : Mem) (a : BitVec 32) (b0 b1 b2 : Byte) :
    ((m.write a [b0]).write (a + BitVec.ofNat 32 1) [b1]).write (a + BitVec.ofNat 32 2) [b2] =
      m.write a [b0, b1, b2] := by
  rw [write2]; exact write_bytes m a [b0, b1] b2 (by simp)

theorem write4 (m : Mem) (a : BitVec 32) (b0 b1 b2 b3 : Byte) :
    (((m.write a [b0]).write (a + BitVec.ofNat 32 1) [b1]).write (a + BitVec.ofNat 32 2) [b2]).write
      (a + BitVec.ofNat 32 3) [b3] =
      m.write a [b0, b1, b2, b3] := by
  rw [write3]; exact write_bytes m a [b0, b1, b2] b3 (by simp)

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
  simp only [isa, test, h]
  have : (BitVec.ofNat 32 m &&& 3#32 = 0#32) ↔ m % 4 = 0 := by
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
  · have : ¬ (BitVec.ofNat 32 m &&& 3#32 = 0#32) := fun h => e (this.mp h)
    simp [e, this]

/-! ## SSE steps as the pure vector functions of `VB64.X86` -/

def loadV (s : State) (b : Reg) (off : Nat) : V :=
  fun i => s.mem (s.r b + BitVec.ofNat 32 off + BitVec.ofNat 32 i.val)

@[simp] theorem loadV_setX (s : State) (d : X) (v) (b : Reg) (off : Nat) :
    loadV (s.setX d v) b off = loadV s b off := rfl

theorem step_loadu (s : State) (d : X) (b : Reg) (off : Nat) :
    step (.loadu d b off) s = s.setX d (loadV s b off) := rfl
theorem step_storeu (s : State) (b : Reg) (off : Nat) (r : X) :
    step (.storeu b off r) s = { s with mem := s.mem.write (s.r b + BitVec.ofNat 32 off) (List.ofFn (s.x r)) } := rfl
theorem step_storeq (s : State) (b : Reg) (off : Nat) (r : X) :
    step (.storeq b off r) s =
      { s with mem := s.mem.write (s.r b + BitVec.ofNat 32 off) ((List.ofFn (s.x r)).take 8) } := rfl
theorem step_stored (s : State) (b : Reg) (off : Nat) (r : X) :
    step (.stored b off r) s =
      { s with mem := s.mem.write (s.r b + BitVec.ofNat 32 off) ((List.ofFn (s.x r)).take 4) } := rfl
theorem step_pshufb (s : State) (d r : X) : step (.pshufb d r) s = s.setX d (X86.pshufbV (s.x d) (s.x r)) := rfl
theorem step_pand (s : State) (d r : X) : step (.pand d r) s = s.setX d (lane (· &&& ·) (s.x d) (s.x r)) := rfl
theorem step_paddb (s : State) (d r : X) : step (.paddb d r) s = s.setX d (lane (· + ·) (s.x d) (s.x r)) := rfl
theorem step_psubusb (s : State) (d r : X) :
    step (.psubusb d r) s = s.setX d (lane (fun a b => if b ≤ a then a - b else 0) (s.x d) (s.x r)) := rfl
theorem step_pcmpeqb (s : State) (d r : X) :
    step (.pcmpeqb d r) s = s.setX d (lane (fun a b => if a = b then 0xFF else 0) (s.x d) (s.x r)) := rfl
theorem step_pcmpgtb (s : State) (d r : X) :
    step (.pcmpgtb d r) s = s.setX d (lane (fun a b => if b.slt a then 0xFF else 0) (s.x d) (s.x r)) := rfl
theorem step_pmulhuw (s : State) (d r : X) : step (.pmulhuw d r) s = s.setX d (X86.mulhuV (s.x d) (s.x r)) := rfl
theorem step_pmullw (s : State) (d r : X) : step (.pmullw d r) s = s.setX d (X86.mulloV (s.x d) (s.x r)) := rfl
theorem step_pmaddubsw (s : State) (d r : X) :
    step (.pmaddubsw d r) s = s.setX d (X86.maddubswV (s.x d) (s.x r)) := rfl
theorem step_pmaddwd (s : State) (d r : X) : step (.pmaddwd d r) s = s.setX d (X86.maddwdV (s.x d) (s.x r)) := rfl
theorem step_psrld (s : State) (d : X) (sh : Nat) : step (.psrld d sh) s = s.setX d (X86.psrldV (s.x d) sh) := rfl
theorem step_psrldq (s : State) (d : X) (sh : Nat) : step (.psrldq d sh) s = s.setX d (X86.psrldqV (s.x d) sh) := rfl

/-- `lane` here and in `VB64.X86` are the same function. -/
theorem lane_eq : @lane = @X86.lane := rfl

macro "vsimp" : tactic => `(tactic|
  simp only [Isa.runBlock, isa_step, step_mov, step_movi, step_add, step_sub, step_and, step_or, step_xor,
    step_not, step_neg, step_addi, step_subi, step_andi, step_shli, step_shri, step_sari, step_ldb, step_stb,
    step_ld32, step_movdqa, step_por, step_pxor, step_loadu, step_storeu, step_storeq, step_stored,
    step_pshufb, step_pand, step_paddb, step_psubusb, step_pcmpeqb, step_pcmpgtb, step_pmulhuw, step_pmullw,
    step_pmaddubsw, step_pmaddwd, step_psrld, step_psrldq, loadV_setX,
    setR_r, setR_x, setR_mem, setX_r, setX_mem, setX_x, withMem_r, withMem_x, withMem_mem,
    List.cons_append, List.nil_append])

/-- A load of a 16-byte table whose bytes are in memory. -/
theorem loadV_of_read {s : State} {b : Reg} {off : Nat} {l : List Byte}
    (h : s.mem.read (s.r b + BitVec.ofNat 32 off) 16 = l) : loadV s b off = X86.vecOf l := by
  funext i
  simp only [loadV, X86.vecOf]
  rw [← h, Mem.read_getD _ _ _ _ i.isLt]

end VB64.X86_32
