import VB64.Machine
import VB64.Arm32.Mem

/-
  WebAssembly subset model (i32 and SIMD128) and binary encoder (TRUSTED).

  WebAssembly is a stack machine. This model has only its locals: every
  instruction reads locals and memory and ends in one `local.set` or one
  store, and the encoder writes that whole expression. It writes the module
  directly, so no assembler is trusted. `r` holds the i32
  locals, of which 0, 1 and 2 are the parameters, and `v` the v128 locals.

  Real addresses do not wrap: an access past the end of linear memory traps.
  The model wraps at 2^32 instead. The `*_safe` theorems put every access
  inside the caller's buffers, so neither case arises.
-/

namespace VB64.Wasm

abbrev Reg := Fin 16
abbrev VReg := Fin 16
abbrev V := Fin 16 → Byte
abbrev Mem32 := Arm32.Mem32

structure State where
  r : Reg → BitVec 32
  v : VReg → V
  mem : Mem32

inductive Instr where
  | mov (d n : Reg)
  | movi (d : Reg) (imm : BitVec 32)
  | addi (d n : Reg) (imm : Nat)
  | subi (d n : Reg) (imm : Nat)
  | andi (d n : Reg) (imm : BitVec 32)
  | ori (d n : Reg) (imm : BitVec 32)
  | add (d n m : Reg)
  | sub (d n m : Reg)
  | and (d n m : Reg)
  | or (d n m : Reg)
  | shli (d n : Reg) (sh : Nat)
  /-- `i32.shr_u` -/
  | shri (d n : Reg) (sh : Nat)
  /-- `i32.eq` with a constant: 1 or 0. -/
  | eqi (d n : Reg) (imm : Nat)
  /-- `i32.ne` with zero: 1 or 0. -/
  | nez (d n : Reg)
  /-- `i32.load8_u` -/
  | ldb (d b : Reg) (off : Nat)
  | ld32 (d b : Reg) (off : Nat)
  | stb (b : Reg) (off : Nat) (s : Reg)
  | st16 (b : Reg) (off : Nat) (s : Reg)
  | st32 (b : Reg) (off : Nat) (s : Reg)
  | vconst (d : VReg) (bytes : List Byte)
  | vload (d : VReg) (b : Reg) (off : Nat)
  | vstore (b : Reg) (off : Nat) (s : VReg)
  /-- `v128.store64_lane` 0: bytes 0..7. -/
  | vstore64 (b : Reg) (off : Nat) (s : VReg)
  /-- `v128.store32_lane` 2: bytes 8..11. -/
  | vstore32 (b : Reg) (off : Nat) (s : VReg)
  /-- `i8x16.swizzle`: byte `m i` of `n`, or 0 if that is 16 or more. -/
  | swizzle (d n m : VReg)
  | vand (d n m : VReg)
  | vor (d n m : VReg)
  | vadd (d n m : VReg)
  /-- `i8x16.sub_sat_u` -/
  | vsubs (d n m : VReg)
  | veq (d n m : VReg)
  /-- `i8x16.lt_s` -/
  | vlt (d n m : VReg)
  /-- `i8x16.shr_u` -/
  | vshr (d n : VReg) (sh : Nat)
  /-- `i32x4.shl` -/
  | wshl (d n : VReg) (sh : Nat)
  /-- `i32x4.shr_u` -/
  | wshr (d n : VReg) (sh : Nat)
  /-- `i32x4.replace_lane 0` -/
  | vins (d n : VReg) (s : Reg)
  /-- `i32x4.extract_lane 0` -/
  | vext (d : Reg) (n : VReg)
  /-- `v128.any_true`: 1 or 0. -/
  | vany (d : Reg) (n : VReg)

inductive Cond where
  /-- unsigned `r ≥ imm` -/
  | geu (r : Reg) (imm : Nat)
  | eqi (r : Reg) (imm : Nat)
  /-- `r mod 4 = 0` -/
  | aligned4 (r : Reg)

def State.setR (s : State) (d : Reg) (val : BitVec 32) : State :=
  { s with r := fun i => if i = d then val else s.r i }
def State.setV (s : State) (d : VReg) (val : V) : State :=
  { s with v := fun i => if i = d then val else s.v i }

def lane (f : Byte → Byte → Byte) (a b : V) : V := fun i => f (a i) (b i)

/-- 32-bit little-endian lane `j`. -/
def w32 (a : V) (j : Fin 4) : BitVec 32 :=
  a ⟨4 * j.val + 3, by omega⟩ ++ a ⟨4 * j.val + 2, by omega⟩ ++
  a ⟨4 * j.val + 1, by omega⟩ ++ a ⟨4 * j.val, by omega⟩
def ofW32 (f : Fin 4 → BitVec 32) : V := fun i =>
  (f ⟨i.val / 4, by omega⟩).extractLsb' (8 * (i.val % 4)) 8

def vecOf (l : List Byte) : V := fun i => l.getD i.val 0
def swizzleV (n m : V) : V := fun i => if h : (m i).toNat < 16 then n ⟨(m i).toNat, h⟩ else 0
def loadV (m : Mem32) (a : BitVec 32) : V := fun i => m (a + BitVec.ofNat 32 i.val)
def insV (n : V) (x : BitVec 32) : V := fun i => if i.val < 4 then x.extractLsb' (8 * i.val) 8 else n i

/-- Little-endian bytes of a word. -/
def le (x : BitVec 32) (n : Nat) : List Byte := List.ofFn (n := n) fun i => x.extractLsb' (8 * i.val) 8

/-- Effective address. -/
def ea (s : State) (b : Reg) (off : Nat) : BitVec 32 := s.r b + BitVec.ofNat 32 off

def State.store (s : State) (b : Reg) (off : Nat) (l : List Byte) : State :=
  { s with mem := s.mem.write (ea s b off) l }

def step : Instr → State → State
  | .mov d n, s => s.setR d (s.r n)
  | .movi d imm, s => s.setR d imm
  | .addi d n imm, s => s.setR d (s.r n + BitVec.ofNat 32 imm)
  | .subi d n imm, s => s.setR d (s.r n - BitVec.ofNat 32 imm)
  | .andi d n imm, s => s.setR d (s.r n &&& imm)
  | .ori d n imm, s => s.setR d (s.r n ||| imm)
  | .add d n m, s => s.setR d (s.r n + s.r m)
  | .sub d n m, s => s.setR d (s.r n - s.r m)
  | .and d n m, s => s.setR d (s.r n &&& s.r m)
  | .or d n m, s => s.setR d (s.r n ||| s.r m)
  | .shli d n sh, s => s.setR d (s.r n <<< sh)
  | .shri d n sh, s => s.setR d (s.r n >>> sh)
  | .eqi d n imm, s => s.setR d (if s.r n = BitVec.ofNat 32 imm then 1 else 0)
  | .nez d n, s => s.setR d (if s.r n = 0 then 0 else 1)
  | .ldb d b off, s => s.setR d ((s.mem (ea s b off)).setWidth 32)
  | .ld32 d b off, s => s.setR d (s.mem (ea s b off + 3) ++ s.mem (ea s b off + 2) ++
      s.mem (ea s b off + 1) ++ s.mem (ea s b off))
  | .stb b off x, s => s.store b off (le (s.r x) 1)
  | .st16 b off x, s => s.store b off (le (s.r x) 2)
  | .st32 b off x, s => s.store b off (le (s.r x) 4)
  | .vconst d bytes, s => s.setV d (vecOf bytes)
  | .vload d b off, s => s.setV d (loadV s.mem (ea s b off))
  | .vstore b off x, s => s.store b off (List.ofFn (s.v x))
  | .vstore64 b off x, s => s.store b off ((List.ofFn (s.v x)).take 8)
  | .vstore32 b off x, s => s.store b off (((List.ofFn (s.v x)).drop 8).take 4)
  | .swizzle d n m, s => s.setV d (swizzleV (s.v n) (s.v m))
  | .vand d n m, s => s.setV d (lane (· &&& ·) (s.v n) (s.v m))
  | .vor d n m, s => s.setV d (lane (· ||| ·) (s.v n) (s.v m))
  | .vadd d n m, s => s.setV d (lane (· + ·) (s.v n) (s.v m))
  | .vsubs d n m, s => s.setV d (lane (fun a b => if b ≤ a then a - b else 0) (s.v n) (s.v m))
  | .veq d n m, s => s.setV d (lane (fun a b => if a = b then 0xFF else 0) (s.v n) (s.v m))
  | .vlt d n m, s => s.setV d (lane (fun a b => if a.slt b then 0xFF else 0) (s.v n) (s.v m))
  | .vshr d n sh, s => s.setV d (fun i => s.v n i >>> sh)
  | .wshl d n sh, s => s.setV d (ofW32 fun j => w32 (s.v n) j <<< sh)
  | .wshr d n sh, s => s.setV d (ofW32 fun j => w32 (s.v n) j >>> sh)
  | .vins d n x, s => s.setV d (insV (s.v n) (s.r x))
  | .vext d n, s => s.setR d (w32 (s.v n) 0)
  | .vany d n, s => s.setR d (if (List.finRange 16).any (fun i => s.v n i != 0) then 1 else 0)

/-- Address of a memory access, reported to the observer. -/
def leak : Instr → State → List Obs
  | .ldb _ b off, s | .ld32 _ b off, s | .stb b off _, s | .st16 b off _, s | .st32 b off _, s
  | .vload _ b off, s | .vstore b off _, s | .vstore64 b off _, s | .vstore32 b off _, s =>
      [.addr ((ea s b off).setWidth 64)]
  | _, _ => []

def test : Cond → State → Bool
  | .geu r imm, s => decide (BitVec.ofNat 32 imm ≤ s.r r)
  | .eqi r imm, s => s.r r == BitVec.ofNat 32 imm
  | .aligned4 r, s => s.r r &&& 3 == 0

abbrev isa : Isa where
  State := State
  Instr := Instr
  Cond := Cond
  step := step
  leak := leak
  test := test

abbrev P := Prog Instr Cond

/-! ## Binary encoding

Opcodes are from the WebAssembly core specification, "Binary Format". -/

abbrev Code := List UInt8

/-- Unsigned LEB128. -/
def uleb (n : Nat) : Code :=
  if h : n < 128 then [n.toUInt8] else (n % 128 + 128).toUInt8 :: uleb (n / 128)
termination_by n
decreasing_by omega

/-- Signed LEB128 of a 32-bit value. -/
def sleb (x : BitVec 32) : Code := go 5 x
where
  go : Nat → BitVec 32 → Code
    | 0, _ => []
    | k + 1, x =>
      let low := (x &&& 127).toNat
      let rest := x.sshiftRight 7
      if (rest = 0 ∧ low < 64) ∨ (rest = -1 ∧ 64 ≤ low) then [low.toUInt8]
      else (low + 128).toUInt8 :: go k rest

def getR (r : Reg) : Code := 0x20 :: uleb r.val
def getV (v : VReg) : Code := 0x20 :: uleb (16 + v.val)
def setRc (d : Reg) (e : Code) : Code := e ++ 0x21 :: uleb d.val
def setVc (d : VReg) (e : Code) : Code := e ++ 0x21 :: uleb (16 + d.val)
def const (x : BitVec 32) : Code := 0x41 :: sleb x
def imm (n : Nat) : Code := const (BitVec.ofNat 32 n)
def simd (op : Nat) : Code := 0xfd :: uleb op
/-- Alignment 0 promises nothing about the address. -/
def memarg (off : Nat) : Code := 0 :: uleb off

def encodeInstr : Instr → Code
  | .mov d n => setRc d (getR n)
  | .movi d x => setRc d (const x)
  | .addi d n k => setRc d (getR n ++ imm k ++ [0x6a])
  | .subi d n k => setRc d (getR n ++ imm k ++ [0x6b])
  | .andi d n x => setRc d (getR n ++ const x ++ [0x71])
  | .ori d n x => setRc d (getR n ++ const x ++ [0x72])
  | .add d n m => setRc d (getR n ++ getR m ++ [0x6a])
  | .sub d n m => setRc d (getR n ++ getR m ++ [0x6b])
  | .and d n m => setRc d (getR n ++ getR m ++ [0x71])
  | .or d n m => setRc d (getR n ++ getR m ++ [0x72])
  | .shli d n sh => setRc d (getR n ++ imm sh ++ [0x74])
  | .shri d n sh => setRc d (getR n ++ imm sh ++ [0x76])
  | .eqi d n k => setRc d (getR n ++ imm k ++ [0x46])
  | .nez d n => setRc d (getR n ++ imm 0 ++ [0x47])
  | .ldb d b off => setRc d (getR b ++ 0x2d :: memarg off)
  | .ld32 d b off => setRc d (getR b ++ 0x28 :: memarg off)
  | .stb b off s => getR b ++ getR s ++ 0x3a :: memarg off
  | .st16 b off s => getR b ++ getR s ++ 0x3b :: memarg off
  | .st32 b off s => getR b ++ getR s ++ 0x36 :: memarg off
  | .vconst d bytes => setVc d (simd 12 ++ (List.range 16).map fun i => (bytes.getD i 0).toNat.toUInt8)
  | .vload d b off => setVc d (getR b ++ simd 0 ++ memarg off)
  | .vstore b off s => getR b ++ getV s ++ simd 11 ++ memarg off
  | .vstore64 b off s => getR b ++ getV s ++ simd 91 ++ memarg off ++ [0]
  | .vstore32 b off s => getR b ++ getV s ++ simd 90 ++ memarg off ++ [2]
  | .swizzle d n m => setVc d (getV n ++ getV m ++ simd 14)
  | .vand d n m => setVc d (getV n ++ getV m ++ simd 78)
  | .vor d n m => setVc d (getV n ++ getV m ++ simd 80)
  | .vadd d n m => setVc d (getV n ++ getV m ++ simd 110)
  | .vsubs d n m => setVc d (getV n ++ getV m ++ simd 115)
  | .veq d n m => setVc d (getV n ++ getV m ++ simd 35)
  | .vlt d n m => setVc d (getV n ++ getV m ++ simd 37)
  | .vshr d n sh => setVc d (getV n ++ imm sh ++ simd 109)
  | .wshl d n sh => setVc d (getV n ++ imm sh ++ simd 171)
  | .wshr d n sh => setVc d (getV n ++ imm sh ++ simd 173)
  | .vins d n s => setVc d (getV n ++ getR s ++ simd 28 ++ [0])
  | .vext d n => setRc d (getV n ++ simd 27 ++ [0])
  | .vany d n => setRc d (getV n ++ simd 83)

def encodeCond : Cond → Code
  | .geu r k => getR r ++ imm k ++ [0x4f]
  | .eqi r k => getR r ++ imm k ++ [0x46]
  | .aligned4 r => getR r ++ imm 3 ++ [0x71, 0x45]

/-- `while` is a `loop` around an `if` whose last instruction branches back:
    label 0 is the `if` and label 1 the `loop`. -/
def encodeProg : P → Code
  | .block is => is.flatMap encodeInstr
  | .seq p q => encodeProg p ++ encodeProg q
  | .ite c p q => encodeCond c ++ [0x04, 0x40] ++ encodeProg p ++ 0x05 :: encodeProg q ++ [0x0b]
  | .while c b => [0x03, 0x40] ++ encodeCond c ++ [0x04, 0x40] ++ encodeProg b ++ [0x0c, 0x01, 0x0b, 0x0b]

def vec (l : List Code) : Code := uleb l.length ++ l.flatten
def sized (c : Code) : Code := uleb c.length ++ c
def section_ (id : UInt8) (l : List Code) : Code := id :: sized (vec l)

/-- Locals 3..15 are i32 and 16..31 v128. Local 0 holds the result. -/
def encodeBody_ (p : P) : Code := sized (vec [[13, 0x7f], [16, 0x7b]] ++ encodeProg p ++ getR 0 ++ [0x0b])

/-- A module that exports its memory, initially one page, and functions of
    type (dst, src, n) → length. -/
def encodeModule (fs : List (String × P)) : Code :=
  [0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00] ++
  section_ 1 [[0x60, 3, 0x7f, 0x7f, 0x7f, 1, 0x7f]] ++
  section_ 3 (fs.map fun _ => [0]) ++
  section_ 5 [[0, 1]] ++
  section_ 7 ((sized "memory".toUTF8.toList ++ [2, 0]) ::
    (List.range fs.length).map fun i => sized (fs.getD i ("", .block [])).1.toUTF8.toList ++ 0 :: uleb i) ++
  section_ 10 (fs.map fun f => encodeBody_ f.2)

end VB64.Wasm
