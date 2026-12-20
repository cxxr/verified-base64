import VB64.Machine
import VB64.X86_32.Mem

/-
  i686 subset model (SSE2/SSSE3, 32-bit registers and addresses) and
  Intel-syntax printer (TRUSTED).

  Eight 32-bit registers (eax ecx edx ebx esp ebp esi edi) and eight xmm
  registers. Memory is 32-bit addressed. There is no RIP-relative
  addressing: the SSSE3 functions build their constant tables on the stack
  with `push imm32` and load them with `movdqu` relative to esp, so the code
  is position independent without a GOT or a call/pop thunk.
  Flags are not modeled: they are only set and consumed inside the branch
  sequences the printer emits for `Cond`. Observed addresses are reported
  zero-extended to 64 bits.
-/

namespace VB64.X86_32

abbrev Reg := Fin 8
abbrev X := Fin 8
abbrev V := Fin 16 → Byte

structure State where
  r : Reg → BitVec 32
  x : X → V
  mem : Mem

def esp : Reg := 4

inductive Instr where
  | mov (d s : Reg)
  | movi (d : Reg) (imm : BitVec 32)
  | add (d s : Reg)
  | sub (d s : Reg)
  | and (d s : Reg)
  | or (d s : Reg)
  | xor (d s : Reg)
  | not (d : Reg)
  | neg (d : Reg)
  | addi (d : Reg) (imm : Nat)
  | subi (d : Reg) (imm : Nat)
  /-- `and d, imm32` -/
  | andi (d : Reg) (imm : Nat)
  | shli (d : Reg) (sh : Nat)
  | shri (d : Reg) (sh : Nat)
  | sari (d : Reg) (sh : Nat)
  /-- `movzx d, byte ptr [b + off]` -/
  | ldb (d b : Reg) (off : Nat)
  /-- `mov byte ptr [b + off], s8` (s must be eax, ecx, edx or ebx) -/
  | stb (b : Reg) (off : Nat) (s : Reg)
  /-- `mov d, dword ptr [b + off]` -/
  | ld32 (d b : Reg) (off : Nat)
  | push (s : Reg)
  /-- `push imm32` -/
  | pushi (imm : BitVec 32)
  | pop (d : Reg)
  | movdqa (d s : X)
  | loadu (d : X) (b : Reg) (off : Nat)
  | storeu (b : Reg) (off : Nat) (s : X)
  /-- `movq qword ptr [b + off], s` -/
  | storeq (b : Reg) (off : Nat) (s : X)
  /-- `movd dword ptr [b + off], s` -/
  | stored (b : Reg) (off : Nat) (s : X)
  | pshufb (d s : X)
  | pand (d s : X)
  | por (d s : X)
  | pxor (d s : X)
  | paddb (d s : X)
  | psubusb (d s : X)
  | pcmpeqb (d s : X)
  | pcmpgtb (d s : X)
  | pmulhuw (d s : X)
  | pmullw (d s : X)
  | pmaddubsw (d s : X)
  | pmaddwd (d s : X)
  | psrld (d : X) (sh : Nat)
  | psrldq (d : X) (sh : Nat)
  | pmovmskb (d : Reg) (s : X)

inductive Cond where
  | geu (r : Reg) (imm : Nat)
  | eqi (r : Reg) (imm : Nat)
  /-- `r mod 4 = 0` -/
  | aligned4 (r : Reg)

def State.setR (s : State) (d : Reg) (val : BitVec 32) : State :=
  { s with r := fun i => if i = d then val else s.r i }

def State.setX (s : State) (d : X) (val : V) : State :=
  { s with x := fun i => if i = d then val else s.x i }

def lane (f : Byte → Byte → Byte) (a b : V) : V := fun i => f (a i) (b i)

def w16 (a : V) (j : Fin 8) : BitVec 16 :=
  a ⟨2 * j.val + 1, by omega⟩ ++ a ⟨2 * j.val, by omega⟩

def w32 (a : V) (j : Fin 4) : BitVec 32 :=
  a ⟨4 * j.val + 3, by omega⟩ ++ a ⟨4 * j.val + 2, by omega⟩ ++
  a ⟨4 * j.val + 1, by omega⟩ ++ a ⟨4 * j.val, by omega⟩

def ofW16 (f : Fin 8 → BitVec 16) : V := fun i =>
  (f ⟨i.val / 2, by omega⟩).extractLsb' (8 * (i.val % 2)) 8

def ofW32 (f : Fin 4 → BitVec 32) : V := fun i =>
  (f ⟨i.val / 4, by omega⟩).extractLsb' (8 * (i.val % 4)) 8

def satS16 (v : Int) : BitVec 16 :=
  BitVec.ofInt 16 (max (-32768) (min 32767 v))

/-- Effective address `b + off`, wrapping modulo 2^32. -/
def ea (s : State) (b : Reg) (off : Nat) : BitVec 32 := s.r b + BitVec.ofNat 32 off

def step : Instr → State → State
  | .mov d s', s => s.setR d (s.r s')
  | .movi d imm, s => s.setR d imm
  | .add d s', s => s.setR d (s.r d + s.r s')
  | .sub d s', s => s.setR d (s.r d - s.r s')
  | .and d s', s => s.setR d (s.r d &&& s.r s')
  | .or d s', s => s.setR d (s.r d ||| s.r s')
  | .xor d s', s => s.setR d (s.r d ^^^ s.r s')
  | .not d, s => s.setR d (~~~(s.r d))
  | .neg d, s => s.setR d (0 - s.r d)
  | .addi d imm, s => s.setR d (s.r d + BitVec.ofNat 32 imm)
  | .subi d imm, s => s.setR d (s.r d - BitVec.ofNat 32 imm)
  | .andi d imm, s => s.setR d (s.r d &&& BitVec.ofNat 32 imm)
  | .shli d sh, s => s.setR d (s.r d <<< sh)
  | .shri d sh, s => s.setR d (s.r d >>> sh)
  | .sari d sh, s => s.setR d ((s.r d).sshiftRight sh)
  | .ldb d b off, s => s.setR d ((s.mem (ea s b off)).zeroExtend 32)
  | .stb b off s', s => { s with mem := s.mem.write (ea s b off) (leBytes (s.r s') 1) }
  | .ld32 d b off, s => s.setR d (rd32 s.mem (ea s b off))
  | .push s', s =>
      let a := s.r esp - 4
      { (s.setR esp a) with mem := s.mem.write a (leBytes (s.r s') 4) }
  | .pushi imm, s =>
      let a := s.r esp - 4
      { (s.setR esp a) with mem := s.mem.write a (leBytes imm 4) }
  | .pop d, s => (s.setR esp (s.r esp + 4)).setR d (rd32 s.mem (s.r esp))
  | .movdqa d s', s => s.setX d (s.x s')
  | .loadu d b off, s => s.setX d (fun i => s.mem (ea s b off + BitVec.ofNat 32 i.val))
  | .storeu b off s', s => { s with mem := s.mem.write (ea s b off) (List.ofFn (s.x s')) }
  | .storeq b off s', s => { s with mem := s.mem.write (ea s b off) ((List.ofFn (s.x s')).take 8) }
  | .stored b off s', s => { s with mem := s.mem.write (ea s b off) ((List.ofFn (s.x s')).take 4) }
  | .pshufb d s', s =>
      s.setX d (fun i =>
        let k := s.x s' i
        if k.msb then 0 else s.x d ⟨k.toNat % 16, Nat.mod_lt _ (by decide)⟩)
  | .pand d s', s => s.setX d (lane (· &&& ·) (s.x d) (s.x s'))
  | .por d s', s => s.setX d (lane (· ||| ·) (s.x d) (s.x s'))
  | .pxor d s', s => s.setX d (lane (· ^^^ ·) (s.x d) (s.x s'))
  | .paddb d s', s => s.setX d (lane (· + ·) (s.x d) (s.x s'))
  | .psubusb d s', s => s.setX d (lane (fun a b => if b ≤ a then a - b else 0) (s.x d) (s.x s'))
  | .pcmpeqb d s', s => s.setX d (lane (fun a b => if a = b then 0xFF else 0) (s.x d) (s.x s'))
  | .pcmpgtb d s', s => s.setX d (lane (fun a b => if b.slt a then 0xFF else 0) (s.x d) (s.x s'))
  | .pmulhuw d s', s =>
      s.setX d (ofW16 fun j => ((w16 (s.x d) j).zeroExtend 32 * (w16 (s.x s') j).zeroExtend 32).extractLsb' 16 16)
  | .pmullw d s', s => s.setX d (ofW16 fun j => w16 (s.x d) j * w16 (s.x s') j)
  | .pmaddubsw d s', s =>
      s.setX d (ofW16 fun j =>
        let a (k : Nat) (h : k < 16) : Int := (s.x d ⟨k, h⟩).toNat
        let b (k : Nat) (h : k < 16) : Int := (s.x s' ⟨k, h⟩).toInt
        satS16 (a (2 * j.val) (by omega) * b (2 * j.val) (by omega) +
                a (2 * j.val + 1) (by omega) * b (2 * j.val + 1) (by omega)))
  | .pmaddwd d s', s =>
      s.setX d (ofW32 fun j =>
        let a (k : Fin 8) : Int := (w16 (s.x d) k).toInt
        let b (k : Fin 8) : Int := (w16 (s.x s') k).toInt
        BitVec.ofInt 32 (a ⟨2 * j.val, by omega⟩ * b ⟨2 * j.val, by omega⟩ +
                         a ⟨2 * j.val + 1, by omega⟩ * b ⟨2 * j.val + 1, by omega⟩))
  | .psrld d sh, s => s.setX d (ofW32 fun j => w32 (s.x d) j >>> sh)
  | .psrldq d sh, s => s.setX d (fun i => if h : i.val + sh < 16 then s.x d ⟨i.val + sh, h⟩ else 0)
  | .pmovmskb d s', s =>
      s.setR d (BitVec.ofNat 32 ((List.finRange 16).foldr
        (fun i acc => (if (s.x s' i).msb then 1 else 0) + 2 * acc) 0))

def obsA (a : BitVec 32) : Obs := .addr (a.setWidth 64)

def leak : Instr → State → List Obs
  | .ldb _ b off, s | .stb b off _, s | .ld32 _ b off, s | .loadu _ b off, s | .storeu b off _, s
  | .storeq b off _, s | .stored b off _, s => [obsA (ea s b off)]
  | .push _, s | .pushi _, s => [obsA (s.r esp - 4)]
  | .pop _, s => [obsA (s.r esp)]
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

/-! ## Printer (Intel syntax) -/

def r32 (r : Reg) : String := #["eax", "ecx", "edx", "ebx", "esp", "ebp", "esi", "edi"][r.val]!
/-- Byte registers; esp/ebp/esi/edi have none in 32-bit mode, and the
    assembler rejects the placeholder. -/
def rb (r : Reg) : String := #["al", "cl", "dl", "bl", "NOBYTE", "NOBYTE", "NOBYTE", "NOBYTE"][r.val]!
def xm (x : X) : String := s!"xmm{x.val}"
def addr (b : Reg) (off : Nat) : String := s!"[{r32 b} + {off}]"
def hex (n : Nat) : String := "0x" ++ String.ofList (Nat.toDigits 16 n)

def printInstr : Instr → List String
  | .mov d s => [s!"mov {r32 d}, {r32 s}"]
  | .movi d imm => [s!"mov {r32 d}, {hex imm.toNat}"]
  | .add d s => [s!"add {r32 d}, {r32 s}"]
  | .sub d s => [s!"sub {r32 d}, {r32 s}"]
  | .and d s => [s!"and {r32 d}, {r32 s}"]
  | .or d s => [s!"or {r32 d}, {r32 s}"]
  | .xor d s => [s!"xor {r32 d}, {r32 s}"]
  | .not d => [s!"not {r32 d}"]
  | .neg d => [s!"neg {r32 d}"]
  | .addi d imm => [s!"add {r32 d}, {imm}"]
  | .subi d imm => [s!"sub {r32 d}, {imm}"]
  | .andi d imm => [s!"and {r32 d}, {hex imm}"]
  | .shli d sh => [s!"shl {r32 d}, {sh}"]
  | .shri d sh => [s!"shr {r32 d}, {sh}"]
  | .sari d sh => [s!"sar {r32 d}, {sh}"]
  | .ldb d b off => [s!"movzx {r32 d}, byte ptr {addr b off}"]
  | .stb b off s => [s!"mov byte ptr {addr b off}, {rb s}"]
  | .ld32 d b off => [s!"mov {r32 d}, dword ptr {addr b off}"]
  | .push s => [s!"push {r32 s}"]
  | .pushi imm => [s!"push {hex imm.toNat}"]
  | .pop d => [s!"pop {r32 d}"]
  | .movdqa d s => [s!"movdqa {xm d}, {xm s}"]
  | .loadu d b off => [s!"movdqu {xm d}, xmmword ptr {addr b off}"]
  | .storeu b off s => [s!"movdqu xmmword ptr {addr b off}, {xm s}"]
  | .storeq b off s => [s!"movq qword ptr {addr b off}, {xm s}"]
  | .stored b off s => [s!"movd dword ptr {addr b off}, {xm s}"]
  | .pshufb d s => [s!"pshufb {xm d}, {xm s}"]
  | .pand d s => [s!"pand {xm d}, {xm s}"]
  | .por d s => [s!"por {xm d}, {xm s}"]
  | .pxor d s => [s!"pxor {xm d}, {xm s}"]
  | .paddb d s => [s!"paddb {xm d}, {xm s}"]
  | .psubusb d s => [s!"psubusb {xm d}, {xm s}"]
  | .pcmpeqb d s => [s!"pcmpeqb {xm d}, {xm s}"]
  | .pcmpgtb d s => [s!"pcmpgtb {xm d}, {xm s}"]
  | .pmulhuw d s => [s!"pmulhuw {xm d}, {xm s}"]
  | .pmullw d s => [s!"pmullw {xm d}, {xm s}"]
  | .pmaddubsw d s => [s!"pmaddubsw {xm d}, {xm s}"]
  | .pmaddwd d s => [s!"pmaddwd {xm d}, {xm s}"]
  | .psrld d sh => [s!"psrld {xm d}, {sh}"]
  | .psrldq d sh => [s!"psrldq {xm d}, {sh}"]
  | .pmovmskb d s => [s!"pmovmskb {r32 d}, {xm s}"]

def branchUnless (c : Cond) (target : String) : List String :=
  match c with
  | .geu r imm => [s!"cmp {r32 r}, {imm}", s!"jb {target}"]
  | .eqi r imm => [s!"cmp {r32 r}, {imm}", s!"jne {target}"]
  | .aligned4 r => [s!"test {r32 r}, 3", s!"jnz {target}"]

def branchIf (c : Cond) (target : String) : List String :=
  match c with
  | .geu r imm => [s!"cmp {r32 r}, {imm}", s!"jae {target}"]
  | .eqi r imm => [s!"cmp {r32 r}, {imm}", s!"je {target}"]
  | .aligned4 r => [s!"test {r32 r}, 3", s!"jz {target}"]

structure PState where
  n : Nat := 0
  text : List String := []

def fresh (pfx : String) : StateM PState String := do
  let s ← get; set { s with n := s.n + 1 }; pure s!"LOCAL({pfx}_{s.n})"

def emit (ls : List String) : StateM PState Unit :=
  modify fun s => { s with text := s.text ++ ls }

def printProg (pfx : String) : P → StateM PState Unit
  | .block is => emit (is.flatMap printInstr)
  | .seq p q => do printProg pfx p; printProg pfx q
  | .ite c p q => do
      let le ← fresh pfx; let lend ← fresh pfx
      emit (branchUnless c le); printProg pfx p; emit [s!"jmp {lend}", s!"{le}:"]
      printProg pfx q; emit [s!"{lend}:"]
  | .while c b => do
      let lbody ← fresh pfx; let ltest ← fresh pfx
      emit [s!"jmp {ltest}", ".p2align 4", s!"{lbody}:"]; printProg pfx b
      emit [s!"{ltest}:"]; emit (branchIf c lbody)

/-- `endbr32` marks the entry as a branch target for systems that enforce IBT. Other
    CPUs treat it as a no-op. -/
def printFunction (name : String) (p : P) : String :=
  let (_, st) := (printProg name p).run {}
  let indent (l : String) := if l.endsWith ":" || l.startsWith "." then l else "    " ++ l
  "\n".intercalate (
    [ ".text", ".p2align 4", s!".globl SYM({name})", s!"HIDDEN(SYM({name}))", s!"TYPE(SYM({name}))",
      s!"SYM({name}):", "    endbr32" ] ++
    st.text.map indent ++ ["    ret", s!"SIZE(SYM({name}))", ""])

end VB64.X86_32
