import VB64.X86.Lemmas

/-! # x86-64: SSE instructions as pure vector functions, and constant tables -/

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace VB64.X86
open Instr

def pshufbV (d s : V) : V := fun i =>
  let k := s i
  if k.msb then 0 else d ⟨k.toNat % 16, Nat.mod_lt _ (by decide)⟩
def mulhuV (a b : V) : V :=
  ofW16 fun j => ((w16 a j).zeroExtend 32 * (w16 b j).zeroExtend 32).extractLsb' 16 16
def mulloV (a b : V) : V := ofW16 fun j => w16 a j * w16 b j
def maddubswV (d s : V) : V :=
  ofW16 fun j =>
    let a (k : Nat) (h : k < 16) : Int := (d ⟨k, h⟩).toNat
    let b (k : Nat) (h : k < 16) : Int := (s ⟨k, h⟩).toInt
    satS16 (a (2 * j.val) (by omega) * b (2 * j.val) (by omega) +
            a (2 * j.val + 1) (by omega) * b (2 * j.val + 1) (by omega))
def maddwdV (d s : V) : V :=
  ofW32 fun j =>
    let a (k : Fin 8) : Int := (w16 d k).toInt
    let b (k : Fin 8) : Int := (w16 s k).toInt
    BitVec.ofInt 32 (a ⟨2 * j.val, by omega⟩ * b ⟨2 * j.val, by omega⟩ +
                     a ⟨2 * j.val + 1, by omega⟩ * b ⟨2 * j.val + 1, by omega⟩)
def psrldV (d : V) (sh : Nat) : V := ofW32 fun j => w32 d j >>> sh
def psrldqV (d : V) (sh : Nat) : V := fun i => if h : i.val + sh < 16 then d ⟨i.val + sh, h⟩ else 0
def loadV (s : State) (b : Reg) (off : Nat) : V :=
  fun i => s.mem (s.r b + BitVec.ofNat 64 off + BitVec.ofNat 64 i.val)

theorem step_loadu (s : State) (d : X) (b : Reg) (off : Nat) :
    step (.loadu d b off) s = s.setX d (loadV s b off) := rfl
theorem step_storeu (s : State) (b : Reg) (off : Nat) (r : X) :
    step (.storeu b off r) s = { s with mem := s.mem.write (s.r b + BitVec.ofNat 64 off) (List.ofFn (s.x r)) } := rfl
theorem step_storeq (s : State) (b : Reg) (off : Nat) (r : X) :
    step (.storeq b off r) s =
      { s with mem := s.mem.write (s.r b + BitVec.ofNat 64 off) ((List.ofFn (s.x r)).take 8) } := rfl
theorem step_stored (s : State) (b : Reg) (off : Nat) (r : X) :
    step (.stored b off r) s =
      { s with mem := s.mem.write (s.r b + BitVec.ofNat 64 off) ((List.ofFn (s.x r)).take 4) } := rfl
theorem step_pshufb (s : State) (d r : X) : step (.pshufb d r) s = s.setX d (pshufbV (s.x d) (s.x r)) := rfl
theorem step_pand (s : State) (d r : X) : step (.pand d r) s = s.setX d (lane (· &&& ·) (s.x d) (s.x r)) := rfl
theorem step_paddb (s : State) (d r : X) : step (.paddb d r) s = s.setX d (lane (· + ·) (s.x d) (s.x r)) := rfl
theorem step_psubusb (s : State) (d r : X) :
    step (.psubusb d r) s = s.setX d (lane (fun a b => if b ≤ a then a - b else 0) (s.x d) (s.x r)) := rfl
theorem step_pcmpeqb (s : State) (d r : X) :
    step (.pcmpeqb d r) s = s.setX d (lane (fun a b => if a = b then 0xFF else 0) (s.x d) (s.x r)) := rfl
theorem step_pcmpgtb (s : State) (d r : X) :
    step (.pcmpgtb d r) s = s.setX d (lane (fun a b => if b.slt a then 0xFF else 0) (s.x d) (s.x r)) := rfl
theorem step_pmulhuw (s : State) (d r : X) : step (.pmulhuw d r) s = s.setX d (mulhuV (s.x d) (s.x r)) := rfl
theorem step_pmullw (s : State) (d r : X) : step (.pmullw d r) s = s.setX d (mulloV (s.x d) (s.x r)) := rfl
theorem step_pmaddubsw (s : State) (d r : X) :
    step (.pmaddubsw d r) s = s.setX d (maddubswV (s.x d) (s.x r)) := rfl
theorem step_pmaddwd (s : State) (d r : X) : step (.pmaddwd d r) s = s.setX d (maddwdV (s.x d) (s.x r)) := rfl
theorem step_psrld (s : State) (d : X) (sh : Nat) : step (.psrld d sh) s = s.setX d (psrldV (s.x d) sh) := rfl
theorem step_psrldq (s : State) (d : X) (sh : Nat) : step (.psrldq d sh) s = s.setX d (psrldqV (s.x d) sh) := rfl

macro "vsimp" : tactic => `(tactic|
  simp only [Isa.runBlock, isa_step, step_mov, step_movi, step_add, step_sub, step_and, step_or, step_xor,
    step_not, step_addi, step_subi, step_andi, step_shli, step_shri, step_sari, step_ldb, step_stb, step_movq,
    step_xconst, step_movdqa, step_por, step_pxor, step_loadu, step_storeu, step_storeq, step_stored,
    step_pshufb, step_pand, step_paddb, step_psubusb, step_pcmpeqb, step_pcmpgtb, step_pmulhuw, step_pmullw,
    step_pmaddubsw, step_pmaddwd, step_psrld, step_psrldq,
    setR_r, setR_x, setR_mem, setX_r, setX_mem, setX_x, withMem_r, withMem_x, withMem_mem,
    List.cons_append, List.nil_append])

/-! ## Constant tables at concrete lanes -/

theorem fin16_val (n : Nat) : (no_index (OfNat.ofNat n : Fin 16)).val = n % 16 := rfl
theorem vecOf_eq (l : List Byte) (i : Fin 16) : vecOf l i = l.getD i.val 0 := rfl

theorem vecOf_dwords (d : Nat) (i : Fin 16) :
    vecOf (dwords d) i = BitVec.ofNat 8 ((d >>> (8 * (i.val % 4))) % 256) := by
  simp [vecOf, dwords, bytes16, List.getD_eq_getElem?_getD]
theorem vecOf_words (w : Nat) (i : Fin 16) :
    vecOf (words w) i = BitVec.ofNat 8 ((w >>> (8 * (i.val % 2))) % 256) := by
  simp [vecOf, words, bytes16, List.getD_eq_getElem?_getD]
theorem vecOf_splat (b : Nat) (i : Fin 16) : vecOf (splat b) i = BitVec.ofNat 8 b := by
  simp only [vecOf, splat, bytes16, List.map_replicate, List.getD_eq_getElem?_getD]
  rw [List.getElem?_replicate_of_lt (by simp)]; rfl

theorem lane_apply (f : Byte → Byte → Byte) (a b : V) (i : Fin 16) : lane f a b i = f (a i) (b i) := rfl

end VB64.X86
