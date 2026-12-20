import VB64.Machine
import VB64.Mem

/-
  x86-64 subset model (SSE2/SSSE3/AVX2) and Intel-syntax printer (TRUSTED).
  `x` holds the low 128 bits of each vector register and `y` the high 128.
  Legacy SSE instructions leave `y` alone, as the hardware does.
  Flags are not modeled: they are only set and consumed inside the branch
  sequences the printer emits for `Cond`.
-/

namespace VB64.X86

abbrev Reg := Fin 16
abbrev X := Fin 16
abbrev V := Fin 16 → Byte

structure State where
  r : Reg → BitVec 64
  x : X → V
  y : X → V
  mem : Mem

/-- The 128-bit register-to-register operations that have a 256-bit VEX form
    acting on each 128-bit half independently. -/
inductive VOp where
  | movdqa | pshufb | pand | por | pxor | paddb | psubusb | pcmpeqb | pcmpgtb
  | pmulhuw | pmullw | pmaddubsw | pmaddwd
  | psrld (sh : Nat)

inductive Instr where
  | mov (d s : Reg)
  | movi (d : Reg) (imm : BitVec 64)
  | add (d s : Reg)
  | sub (d s : Reg)
  | and (d s : Reg)
  | or (d s : Reg)
  | xor (d s : Reg)
  | not (d : Reg)
  | addi (d : Reg) (imm : Nat)
  | subi (d : Reg) (imm : Nat)
  /-- `and d, imm` with a non-negative 31-bit immediate. -/
  | andi (d : Reg) (imm : Nat)
  | shli (d : Reg) (sh : Nat)
  | shri (d : Reg) (sh : Nat)
  | sari (d : Reg) (sh : Nat)
  /-- `movzx d32, byte ptr [b + off]` -/
  | ldb (d b : Reg) (off : Nat)
  /-- `mov byte ptr [b + off], s8` -/
  | stb (b : Reg) (off : Nat) (s : Reg)
  | movq (d : X) (s : Reg)
  | xconst (d : X) (bytes : List Byte)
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
  /-- VEX.256 form of `op d, s`: the SSE operation on both 128-bit halves. -/
  | v256 (op : VOp) (d s : X)
  /-- `vbroadcasti128 ymm d, [rip + table]` -/
  | vconst (d : X) (bytes : List Byte)
  /-- `vmovdqu xmm d, [b + off]`: VEX.128 load, zeroing the high half. -/
  | vloadx (d : X) (b : Reg) (off : Nat)
  /-- `vinserti128 ymm d, ymm d, [b + off], 1` -/
  | vinsert (d : X) (b : Reg) (off : Nat)
  /-- `vmovdqu ymmword ptr [b + off], ymm s` -/
  | vstore (b : Reg) (off : Nat) (s : X)
  /-- `vextracti128 xmm d, ymm s, 1` -/
  | vextract (d s : X)
  /-- `vmovq qword ptr [b + off], xmm s` -/
  | vstoreq (b : Reg) (off : Nat) (s : X)
  /-- `vpextrd dword ptr [b + off], xmm s, 2`: bytes 8..11 of the low half. -/
  | vstored2 (b : Reg) (off : Nat) (s : X)
  | vzeroupper

inductive Cond where
  | geu (r : Reg) (imm : Nat)
  | eqi (r : Reg) (imm : Nat)
  /-- `r mod 4 = 0` -/
  | aligned4 (r : Reg)

def State.setR (s : State) (d : Reg) (val : BitVec 64) : State :=
  { s with r := fun i => if i = d then val else s.r i }

def State.setX (s : State) (d : X) (val : V) : State :=
  { s with x := fun i => if i = d then val else s.x i }

def VOp.sse : VOp → X → X → Instr
  | .movdqa, d, s => .movdqa d s
  | .pshufb, d, s => .pshufb d s
  | .pand, d, s => .pand d s
  | .por, d, s => .por d s
  | .pxor, d, s => .pxor d s
  | .paddb, d, s => .paddb d s
  | .psubusb, d, s => .psubusb d s
  | .pcmpeqb, d, s => .pcmpeqb d s
  | .pcmpgtb, d, s => .pcmpgtb d s
  | .pmulhuw, d, s => .pmulhuw d s
  | .pmullw, d, s => .pmullw d s
  | .pmaddubsw, d, s => .pmaddubsw d s
  | .pmaddwd, d, s => .pmaddwd d s
  | .psrld sh, d, _ => .psrld d sh

def lane (f : Byte → Byte → Byte) (a b : V) : V := fun i => f (a i) (b i)

/-- 16-bit little-endian lane `j` of a vector. -/
def w16 (a : V) (j : Fin 8) : BitVec 16 :=
  a ⟨2 * j.val + 1, by omega⟩ ++ a ⟨2 * j.val, by omega⟩

/-- 32-bit little-endian lane `j`. -/
def w32 (a : V) (j : Fin 4) : BitVec 32 :=
  a ⟨4 * j.val + 3, by omega⟩ ++ a ⟨4 * j.val + 2, by omega⟩ ++
  a ⟨4 * j.val + 1, by omega⟩ ++ a ⟨4 * j.val, by omega⟩

def ofW16 (f : Fin 8 → BitVec 16) : V := fun i =>
  (f ⟨i.val / 2, by omega⟩).extractLsb' (8 * (i.val % 2)) 8

def ofW32 (f : Fin 4 → BitVec 32) : V := fun i =>
  (f ⟨i.val / 4, by omega⟩).extractLsb' (8 * (i.val % 4)) 8

def satS16 (v : Int) : BitVec 16 :=
  BitVec.ofInt 16 (max (-32768) (min 32767 v))

def vecOf (bytes : List Byte) : V := fun i => bytes.getD i.val 0

/-- One 128-bit half of a `v256` operation, as the SSE instruction computes it. -/
def vopF : VOp → V → V → V
  | .movdqa, _, b => b
  | .pshufb, a, b => fun i => let k := b i; if k.msb then 0 else a ⟨k.toNat % 16, Nat.mod_lt _ (by decide)⟩
  | .pand, a, b => lane (· &&& ·) a b
  | .por, a, b => lane (· ||| ·) a b
  | .pxor, a, b => lane (· ^^^ ·) a b
  | .paddb, a, b => lane (· + ·) a b
  | .psubusb, a, b => lane (fun a b => if b ≤ a then a - b else 0) a b
  | .pcmpeqb, a, b => lane (fun a b => if a = b then 0xFF else 0) a b
  | .pcmpgtb, a, b => lane (fun a b => if b.slt a then 0xFF else 0) a b
  | .pmulhuw, a, b => ofW16 fun j => ((w16 a j).zeroExtend 32 * (w16 b j).zeroExtend 32).extractLsb' 16 16
  | .pmullw, a, b => ofW16 fun j => w16 a j * w16 b j
  | .pmaddubsw, a, b => ofW16 fun j =>
      let a' (k : Nat) (h : k < 16) : Int := (a ⟨k, h⟩).toNat
      let b' (k : Nat) (h : k < 16) : Int := (b ⟨k, h⟩).toInt
      satS16 (a' (2 * j.val) (by omega) * b' (2 * j.val) (by omega) +
              a' (2 * j.val + 1) (by omega) * b' (2 * j.val + 1) (by omega))
  | .pmaddwd, a, b => ofW32 fun j =>
      let a' (k : Fin 8) : Int := (w16 a k).toInt
      let b' (k : Fin 8) : Int := (w16 b k).toInt
      BitVec.ofInt 32 (a' ⟨2 * j.val, by omega⟩ * b' ⟨2 * j.val, by omega⟩ +
                       a' ⟨2 * j.val + 1, by omega⟩ * b' ⟨2 * j.val + 1, by omega⟩)
  | .psrld sh, a, _ => ofW32 fun j => w32 a j >>> sh

def step : Instr → State → State
  | .v256 op d s', s =>
      { s with x := fun i => if i = d then vopF op (s.x d) (s.x s') else s.x i,
               y := fun i => if i = d then vopF op (s.y d) (s.y s') else s.y i }
  | .vconst d bytes, s => { s with x := fun i => if i = d then vecOf bytes else s.x i,
                                   y := fun i => if i = d then vecOf bytes else s.y i }
  | .vloadx d b off, s =>
      { s with x := fun i => if i = d then (fun j => s.mem (s.r b + BitVec.ofNat 64 off + BitVec.ofNat 64 j.val))
                             else s.x i,
               y := fun i => if i = d then (fun _ => 0) else s.y i }
  | .vinsert d b off, s =>
      { s with y := fun i => if i = d then (fun j => s.mem (s.r b + BitVec.ofNat 64 off + BitVec.ofNat 64 j.val))
                             else s.y i }
  | .vstore b off s', s =>
      { s with mem := s.mem.write (s.r b + BitVec.ofNat 64 off) (List.ofFn (s.x s') ++ List.ofFn (s.y s')) }
  | .vextract d s', s =>
      { s with x := fun i => if i = d then s.y s' else s.x i, y := fun i => if i = d then (fun _ => 0) else s.y i }
  | .vstoreq b off s', s =>
      { s with mem := s.mem.write (s.r b + BitVec.ofNat 64 off) ((List.ofFn (s.x s')).take 8) }
  | .vstored2 b off s', s =>
      { s with mem := s.mem.write (s.r b + BitVec.ofNat 64 off) (((List.ofFn (s.x s')).drop 8).take 4) }
  | .vzeroupper, s => { s with y := fun _ _ => 0 }
  | .mov d s', s => s.setR d (s.r s')
  | .movi d imm, s => s.setR d imm
  | .add d s', s => s.setR d (s.r d + s.r s')
  | .sub d s', s => s.setR d (s.r d - s.r s')
  | .and d s', s => s.setR d (s.r d &&& s.r s')
  | .or d s', s => s.setR d (s.r d ||| s.r s')
  | .xor d s', s => s.setR d (s.r d ^^^ s.r s')
  | .not d, s => s.setR d (~~~(s.r d))
  | .addi d imm, s => s.setR d (s.r d + BitVec.ofNat 64 imm)
  | .subi d imm, s => s.setR d (s.r d - BitVec.ofNat 64 imm)
  | .andi d imm, s => s.setR d (s.r d &&& BitVec.ofNat 64 imm)
  | .shli d sh, s => s.setR d (s.r d <<< sh)
  | .shri d sh, s => s.setR d (s.r d >>> sh)
  | .sari d sh, s => s.setR d ((s.r d).sshiftRight sh)
  | .ldb d b off, s => s.setR d ((s.mem (s.r b + BitVec.ofNat 64 off)).zeroExtend 64)
  | .stb b off s', s => { s with mem := s.mem.write (s.r b + BitVec.ofNat 64 off) (leBytes (s.r s') 1) }
  | .movq d s', s => s.setX d (fun i => if i.val < 8 then (s.r s').extractLsb' (8 * i.val) 8 else 0)
  | .xconst d bytes, s => s.setX d (vecOf bytes)
  | .movdqa d s', s => s.setX d (s.x s')
  | .loadu d b off, s =>
      s.setX d (fun i => s.mem (s.r b + BitVec.ofNat 64 off + BitVec.ofNat 64 i.val))
  | .storeu b off s', s =>
      { s with mem := s.mem.write (s.r b + BitVec.ofNat 64 off) (List.ofFn (s.x s')) }
  | .storeq b off s', s =>
      { s with mem := s.mem.write (s.r b + BitVec.ofNat 64 off) ((List.ofFn (s.x s')).take 8) }
  | .stored b off s', s =>
      { s with mem := s.mem.write (s.r b + BitVec.ofNat 64 off) ((List.ofFn (s.x s')).take 4) }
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
      s.setR d (BitVec.ofNat 64 ((List.finRange 16).foldr
        (fun i acc => (if (s.x s' i).msb then 1 else 0) + 2 * acc) 0))

def leak : Instr → State → List Obs
  | .ldb _ b off, s | .stb b off _, s | .loadu _ b off, s | .storeu b off _, s
  | .storeq b off _, s | .stored b off _, s | .vloadx _ b off, s | .vinsert _ b off, s
  | .vstore b off _, s | .vstoreq b off _, s | .vstored2 b off _, s => [.addr (s.r b + BitVec.ofNat 64 off)]
  | _, _ => []

def test : Cond → State → Bool
  | .geu r imm, s => decide (BitVec.ofNat 64 imm ≤ s.r r)
  | .eqi r imm, s => s.r r == BitVec.ofNat 64 imm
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

def r64 (r : Reg) : String :=
  #["rax", "rcx", "rdx", "rbx", "rsp", "rbp", "rsi", "rdi",
    "r8", "r9", "r10", "r11", "r12", "r13", "r14", "r15"][r.val]!
def r32 (r : Reg) : String :=
  #["eax", "ecx", "edx", "ebx", "esp", "ebp", "esi", "edi",
    "r8d", "r9d", "r10d", "r11d", "r12d", "r13d", "r14d", "r15d"][r.val]!
def rb (r : Reg) : String :=
  #["al", "cl", "dl", "bl", "spl", "bpl", "sil", "dil",
    "r8b", "r9b", "r10b", "r11b", "r12b", "r13b", "r14b", "r15b"][r.val]!
def xm (x : X) : String := s!"xmm{x.val}"
def ym (x : X) : String := s!"ymm{x.val}"
def addr (b : Reg) (off : Nat) : String := s!"[{r64 b} + {off}]"
def hexByte (b : Byte) : String := s!"0x{String.ofList (Nat.toDigits 16 b.toNat)}"

def VOp.name : VOp → String
  | .movdqa => "movdqa" | .pshufb => "pshufb" | .pand => "pand" | .por => "por" | .pxor => "pxor"
  | .paddb => "paddb" | .psubusb => "psubusb" | .pcmpeqb => "pcmpeqb" | .pcmpgtb => "pcmpgtb"
  | .pmulhuw => "pmulhuw" | .pmullw => "pmullw" | .pmaddubsw => "pmaddubsw" | .pmaddwd => "pmaddwd"
  | .psrld _ => "psrld"

def printInstr (lbl : String) : Instr → List String × List String
  | .mov d s => ([s!"mov {r64 d}, {r64 s}"], [])
  | .movi d imm =>
      ([if imm.toNat < 2 ^ 31 then s!"mov {r64 d}, {imm.toNat}" else s!"movabs {r64 d}, {imm.toNat}"], [])
  | .add d s => ([s!"add {r64 d}, {r64 s}"], [])
  | .sub d s => ([s!"sub {r64 d}, {r64 s}"], [])
  | .and d s => ([s!"and {r64 d}, {r64 s}"], [])
  | .or d s => ([s!"or {r64 d}, {r64 s}"], [])
  | .xor d s => ([s!"xor {r64 d}, {r64 s}"], [])
  | .not d => ([s!"not {r64 d}"], [])
  | .addi d imm => ([s!"add {r64 d}, {imm}"], [])
  | .subi d imm => ([s!"sub {r64 d}, {imm}"], [])
  | .andi d imm => ([s!"and {r64 d}, {imm}"], [])
  | .shli d sh => ([s!"shl {r64 d}, {sh}"], [])
  | .shri d sh => ([s!"shr {r64 d}, {sh}"], [])
  | .sari d sh => ([s!"sar {r64 d}, {sh}"], [])
  | .ldb d b off => ([s!"movzx {r32 d}, byte ptr {addr b off}"], [])
  | .stb b off s => ([s!"mov byte ptr {addr b off}, {rb s}"], [])
  | .movq d s => ([s!"movq {xm d}, {r64 s}"], [])
  | .xconst d bytes =>
      ([s!"movdqa {xm d}, xmmword ptr [rip + {lbl}]"],
       [".p2align 4", s!"{lbl}:", ".byte " ++ ", ".intercalate
         ((List.range 16).map fun i => hexByte (bytes.getD i 0))])
  | .movdqa d s => ([s!"movdqa {xm d}, {xm s}"], [])
  | .loadu d b off => ([s!"movdqu {xm d}, xmmword ptr {addr b off}"], [])
  | .storeu b off s => ([s!"movdqu xmmword ptr {addr b off}, {xm s}"], [])
  | .storeq b off s => ([s!"movq qword ptr {addr b off}, {xm s}"], [])
  | .stored b off s => ([s!"movd dword ptr {addr b off}, {xm s}"], [])
  | .pshufb d s => ([s!"pshufb {xm d}, {xm s}"], [])
  | .pand d s => ([s!"pand {xm d}, {xm s}"], [])
  | .por d s => ([s!"por {xm d}, {xm s}"], [])
  | .pxor d s => ([s!"pxor {xm d}, {xm s}"], [])
  | .paddb d s => ([s!"paddb {xm d}, {xm s}"], [])
  | .psubusb d s => ([s!"psubusb {xm d}, {xm s}"], [])
  | .pcmpeqb d s => ([s!"pcmpeqb {xm d}, {xm s}"], [])
  | .pcmpgtb d s => ([s!"pcmpgtb {xm d}, {xm s}"], [])
  | .pmulhuw d s => ([s!"pmulhuw {xm d}, {xm s}"], [])
  | .pmullw d s => ([s!"pmullw {xm d}, {xm s}"], [])
  | .pmaddubsw d s => ([s!"pmaddubsw {xm d}, {xm s}"], [])
  | .pmaddwd d s => ([s!"pmaddwd {xm d}, {xm s}"], [])
  | .psrld d sh => ([s!"psrld {xm d}, {sh}"], [])
  | .psrldq d sh => ([s!"psrldq {xm d}, {sh}"], [])
  | .pmovmskb d s => ([s!"pmovmskb {r32 d}, {xm s}"], [])
  | .v256 op d s => (match op with
      | .movdqa => [s!"vmovdqa {ym d}, {ym s}"]
      | .psrld sh => [s!"vpsrld {ym d}, {ym d}, {sh}"]
      | op => [s!"v{VOp.name op} {ym d}, {ym d}, {ym s}"], [])
  | .vconst d bytes =>
      ([s!"vbroadcasti128 {ym d}, xmmword ptr [rip + {lbl}]"],
       [".p2align 4", s!"{lbl}:", ".byte " ++ ", ".intercalate
         ((List.range 16).map fun i => hexByte (bytes.getD i 0))])
  | .vloadx d b off => ([s!"vmovdqu {xm d}, xmmword ptr {addr b off}"], [])
  | .vinsert d b off => ([s!"vinserti128 {ym d}, {ym d}, xmmword ptr {addr b off}, 1"], [])
  | .vstore b off s => ([s!"vmovdqu ymmword ptr {addr b off}, {ym s}"], [])
  | .vextract d s => ([s!"vextracti128 {xm d}, {ym s}, 1"], [])
  | .vstoreq b off s => ([s!"vmovq qword ptr {addr b off}, {xm s}"], [])
  | .vstored2 b off s => ([s!"vpextrd dword ptr {addr b off}, {xm s}, 2"], [])
  | .vzeroupper => (["vzeroupper"], [])

def branchUnless (c : Cond) (target : String) : List String :=
  match c with
  | .geu r imm => [s!"cmp {r64 r}, {imm}", s!"jb {target}"]
  | .eqi r imm => [s!"cmp {r64 r}, {imm}", s!"jne {target}"]
  | .aligned4 r => [s!"test {r64 r}, 3", s!"jnz {target}"]

def branchIf (c : Cond) (target : String) : List String :=
  match c with
  | .geu r imm => [s!"cmp {r64 r}, {imm}", s!"jae {target}"]
  | .eqi r imm => [s!"cmp {r64 r}, {imm}", s!"je {target}"]
  | .aligned4 r => [s!"test {r64 r}, 3", s!"jz {target}"]

structure PState where
  n : Nat := 0
  text : List String := []
  data : List String := []

def fresh (pfx : String) : StateM PState String := do
  let s ← get; set { s with n := s.n + 1 }; pure s!"LOCAL({pfx}_{s.n})"

def emit (ls : List String) : StateM PState Unit :=
  modify fun s => { s with text := s.text ++ ls }

def printProg (pfx : String) : P → StateM PState Unit
  | .block is => is.forM fun i => do
      let l ← fresh pfx
      let (t, d) := printInstr l i
      emit t; modify fun s => { s with data := s.data ++ d }
  | .seq p q => do printProg pfx p; printProg pfx q
  | .ite c p q => do
      let le ← fresh pfx; let lend ← fresh pfx
      emit (branchUnless c le); printProg pfx p; emit [s!"jmp {lend}", s!"{le}:"]
      printProg pfx q; emit [s!"{lend}:"]
  | .while c b => do
      let lbody ← fresh pfx; let ltest ← fresh pfx
      emit [s!"jmp {ltest}", ".p2align 4", s!"{lbody}:"]; printProg pfx b
      emit [s!"{ltest}:"]; emit (branchIf c lbody)

/-- `endbr64` marks the entry as a branch target for systems that enforce IBT. Other
    CPUs treat it as a no-op. -/
def printFunction (name : String) (p : P) : String :=
  let (_, st) := (printProg name p).run {}
  let indent (l : String) := if l.endsWith ":" || l.startsWith "." then l else "    " ++ l
  "\n".intercalate (
    [ ".text", ".p2align 4", s!".globl SYM({name})", s!"HIDDEN(SYM({name}))", s!"TYPE(SYM({name}))",
      s!"SYM({name}):", "    endbr64" ] ++
    st.text.map indent ++ ["    ret"] ++ st.data ++ [s!"SIZE(SYM({name}))", ""])

end VB64.X86
