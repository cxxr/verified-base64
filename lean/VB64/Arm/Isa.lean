import VB64.Machine
import VB64.Mem

/-
  AArch64 subset model and printer (TRUSTED).

  Registers are 64-bit; `w`-register forms print where the architecture
  zero-extends identically. Vector registers are 16 byte lanes. `dit` is
  PSTATE.DIT (FEAT_DIT, data-independent timing).
-/

namespace VB64.Arm

abbrev Reg := Fin 32
abbrev V := Fin 16 → Byte

structure State where
  x : Reg → BitVec 64
  v : Reg → V
  mem : Mem
  dit : Bool

inductive Instr where
  | movz (d : Reg) (imm : Nat)
  | addi (d n : Reg) (imm : Nat)
  | subi (d n : Reg) (imm : Nat)
  | add (d n m : Reg)
  | sub (d n m : Reg)
  | and (d n m : Reg)
  | orr (d n m : Reg)
  | bic (d n m : Reg)
  | orn (d n m : Reg)
  | lsli (d n : Reg) (sh : Nat)
  | lsri (d n : Reg) (sh : Nat)
  | asri (d n : Reg) (sh : Nat)
  /-- `and xd, xn, #(2^k - 1)` -/
  | andm (d n : Reg) (k : Nat)
  | ldrb (d n : Reg) (off : Nat)
  | strb (t n : Reg) (off : Nat)
  | strh (t n : Reg) (off : Nat)
  | strw (t n : Reg) (off : Nat)
  /-- Load `k` vector registers starting at `t` from a read-only table. -/
  | vtable (t : Reg) (k : Nat) (bytes : List Byte)
  | ld3 (t n : Reg)
  | ld4 (t n : Reg)
  | st3 (t n : Reg)
  | st4 (t n : Reg)
  | movi (d : Reg) (imm : Byte)
  | ushr (d n : Reg) (sh : Nat)
  | shl (d n : Reg) (sh : Nat)
  | vand (d n m : Reg)
  | vorr (d n m : Reg)
  | vsub (d n m : Reg)
  | tbl4 (d t m : Reg)
  | tbx4 (d t m : Reg)
  | umaxv (d n : Reg)
  | umov (d n : Reg)
  /-- `ldr q{t}, [x{n}]`: 16 bytes into a vector register. -/
  | ldrq (t n : Reg)
  /-- `str q{t}, [x{n}]` -/
  | strq (t n : Reg)
  /-- Per-lane shift by a signed byte: left if non-negative, else right. -/
  | ushl (d n m : Reg)
  /-- `movi v{d}.16b, #0` then `ins v{d}.s[0], w{n}`: low 32 bits into lanes 0..3,
      other lanes zeroed. `fmov` does the same but PSTATE.DIT does not cover it. -/
  | insw (d n : Reg)
  /-- `umov w{d}, v{n}.s[0]`: lanes 0..3 into the low 32 bits, zero-extended. -/
  | umovw (d n : Reg)
  /-- `mrs x{d}, DIT`: bit 24 holds PSTATE.DIT, all other bits read as zero. -/
  | mrsDit (d : Reg)
  /-- `msr DIT, #b` -/
  | ditSet (b : Bool)

inductive Cond where
  /-- unsigned `xr ≥ imm` -/
  | geu (r : Reg) (imm : Nat)
  | eqi (r : Reg) (imm : Nat)
  /-- `xr mod 4 = 0` -/
  | aligned4 (r : Reg)

def State.setX (s : State) (d : Reg) (val : BitVec 64) : State :=
  { s with x := fun r => if r = d then val else s.x r }

def State.setV (s : State) (d : Reg) (val : V) : State :=
  { s with v := fun r => if r = d then val else s.v r }

def rAdd (t : Reg) (j : Nat) : Reg := t + Fin.ofNat 32 j

def lane (f : Byte → Byte → Byte) (a b : V) : V := fun i => f (a i) (b i)

def ushlB (x sh : Byte) : Byte := if sh.msb then x >>> (-sh).toNat else x <<< sh.toNat

def tblLookup (t0 t1 t2 t3 : V) (idx : Byte) (dflt : Byte) : Byte :=
  if h : idx.toNat < 64 then
    let k := idx.toNat
    let reg := if k < 16 then t0 else if k < 32 then t1 else if k < 48 then t2 else t3
    reg ⟨k % 16, Nat.mod_lt _ (by decide)⟩
  else dflt

/-- Bytes `16*j .. 16*j+15` of a table as a vector (zero beyond its end). -/
def tableReg (bytes : List Byte) (j : Nat) : V := fun i => bytes.getD (16 * j + i.val) 0

def State.setVs (s : State) (t : Reg) : List V → State
  | [] => s
  | val :: vals => (s.setV t val).setVs (rAdd t 1) vals

/-- Deinterleaving load of `k` registers: lane `i` of register `j` is byte `k*i + j`. -/
def ldN (s : State) (k : Nat) (t n : Reg) : State :=
  let base := s.x n
  let regs := List.ofFn (n := k) fun j => (fun i : Fin 16 => s.mem (base + BitVec.ofNat 64 (k * i.val + j.val)))
  (s.setVs t regs).setX n (base + BitVec.ofNat 64 (16 * k))

/-- Interleaving store of `k` registers. -/
def stN (s : State) (k : Nat) (t n : Reg) : State :=
  let base := s.x n
  let reg (j : Nat) : V := s.v (rAdd t j)
  let bytes := List.ofFn (n := 16 * k) fun p => reg (p.val % k) ⟨(p.val / k) % 16, Nat.mod_lt _ (by decide)⟩
  ({ s with mem := s.mem.write base bytes }).setX n (base + BitVec.ofNat 64 (16 * k))

def step : Instr → State → State
  | .movz d imm, s => s.setX d (BitVec.ofNat 64 imm)
  | .addi d n imm, s => s.setX d (s.x n + BitVec.ofNat 64 imm)
  | .subi d n imm, s => s.setX d (s.x n - BitVec.ofNat 64 imm)
  | .add d n m, s => s.setX d (s.x n + s.x m)
  | .sub d n m, s => s.setX d (s.x n - s.x m)
  | .and d n m, s => s.setX d (s.x n &&& s.x m)
  | .orr d n m, s => s.setX d (s.x n ||| s.x m)
  | .bic d n m, s => s.setX d (s.x n &&& ~~~(s.x m))
  | .orn d n m, s => s.setX d (s.x n ||| ~~~(s.x m))
  | .lsli d n sh, s => s.setX d (s.x n <<< sh)
  | .lsri d n sh, s => s.setX d (s.x n >>> sh)
  | .asri d n sh, s => s.setX d ((s.x n).sshiftRight sh)
  | .andm d n k, s => s.setX d (s.x n &&& BitVec.ofNat 64 (2 ^ k - 1))
  | .ldrb d n off, s => s.setX d ((s.mem (s.x n + BitVec.ofNat 64 off)).zeroExtend 64)
  | .strb t n off, s => { s with mem := s.mem.write (s.x n + BitVec.ofNat 64 off) (leBytes (s.x t) 1) }
  | .strh t n off, s => { s with mem := s.mem.write (s.x n + BitVec.ofNat 64 off) (leBytes (s.x t) 2) }
  | .strw t n off, s => { s with mem := s.mem.write (s.x n + BitVec.ofNat 64 off) (leBytes (s.x t) 4) }
  | .vtable t k bytes, s => s.setVs t (List.ofFn (n := k) fun j => tableReg bytes j.val)
  | .ld3 t n, s => ldN s 3 t n
  | .ld4 t n, s => ldN s 4 t n
  | .st3 t n, s => stN s 3 t n
  | .st4 t n, s => stN s 4 t n
  | .movi d imm, s => s.setV d (fun _ => imm)
  | .ushr d n sh, s => s.setV d (fun i => s.v n i >>> sh)
  | .shl d n sh, s => s.setV d (fun i => s.v n i <<< sh)
  | .vand d n m, s => s.setV d (lane (· &&& ·) (s.v n) (s.v m))
  | .vorr d n m, s => s.setV d (lane (· ||| ·) (s.v n) (s.v m))
  | .vsub d n m, s => s.setV d (lane (· - ·) (s.v n) (s.v m))
  | .tbl4 d t m, s =>
      let r (j : Nat) := s.v (rAdd t j)
      s.setV d (fun i => tblLookup (r 0) (r 1) (r 2) (r 3) (s.v m i) 0)
  | .tbx4 d t m, s =>
      let r (j : Nat) := s.v (rAdd t j)
      s.setV d (fun i => tblLookup (r 0) (r 1) (r 2) (r 3) (s.v m i) (s.v d i))
  | .umaxv d n, s =>
      let mx := (List.finRange 16).foldl (fun acc i => if acc < s.v n i then s.v n i else acc) 0
      s.setV d (fun i => if i.val = 0 then mx else 0)
  | .umov d n, s => s.setX d ((s.v n 0).zeroExtend 64)
  | .ldrq t n, s => s.setV t (fun i => s.mem (s.x n + BitVec.ofNat 64 i.val))
  | .strq t n, s => { s with mem := s.mem.write (s.x n) (List.ofFn (s.v t)) }
  | .ushl d n m, s => s.setV d (lane ushlB (s.v n) (s.v m))
  | .insw d n, s => s.setV d (fun i => if i.val < 4 then (s.x n).extractLsb' (8 * i.val) 8 else 0)
  | .umovw d n, s => s.setX d ((s.v n 3 ++ s.v n 2 ++ s.v n 1 ++ s.v n 0).zeroExtend 64)
  | .mrsDit d, s => s.setX d (if s.dit then BitVec.ofNat 64 (2 ^ 24) else 0)
  | .ditSet b, s => { s with dit := b }

def leak : Instr → State → List Obs
  | .ldrb _ n off, s | .strb _ n off, s | .strh _ n off, s | .strw _ n off, s =>
      [.addr (s.x n + BitVec.ofNat 64 off)]
  | .ld3 _ n, s | .ld4 _ n, s | .st3 _ n, s | .st4 _ n, s | .ldrq _ n, s | .strq _ n, s => [.addr (s.x n)]
  | _, _ => []

def test : Cond → State → Bool
  | .geu r imm, s => decide (BitVec.ofNat 64 imm ≤ s.x r)
  | .eqi r imm, s => s.x r == BitVec.ofNat 64 imm
  | .aligned4 r, s => s.x r &&& 3 == 0

abbrev isa : Isa where
  State := State
  Instr := Instr
  Cond := Cond
  step := step
  leak := leak
  test := test

abbrev P := Prog Instr Cond

/-! ## Printer -/

def xr (r : Reg) : String := s!"x{r.val}"
def wr (r : Reg) : String := s!"w{r.val}"
def vb (r : Reg) : String := s!"v{r.val}.16b"
def vlist (t : Reg) (k : Nat) : String :=
  "{" ++ ", ".intercalate ((List.range k).map fun j => vb (rAdd t j)) ++ "}"

def hexByte (b : Byte) : String := s!"0x{String.ofList (Nat.toDigits 16 b.toNat)}"

/-- Returns the instruction text and any read-only data it needs. -/
def printInstr (lbl : String) : Instr → List String × List String
  | .movz d imm => ([s!"mov {xr d}, #{imm}"], [])
  | .addi d n imm => ([s!"add {xr d}, {xr n}, #{imm}"], [])
  | .subi d n imm => ([s!"sub {xr d}, {xr n}, #{imm}"], [])
  | .add d n m => ([s!"add {xr d}, {xr n}, {xr m}"], [])
  | .sub d n m => ([s!"sub {xr d}, {xr n}, {xr m}"], [])
  | .and d n m => ([s!"and {xr d}, {xr n}, {xr m}"], [])
  | .orr d n m => ([s!"orr {xr d}, {xr n}, {xr m}"], [])
  | .bic d n m => ([s!"bic {xr d}, {xr n}, {xr m}"], [])
  | .orn d n m => ([s!"orn {xr d}, {xr n}, {xr m}"], [])
  | .lsli d n sh => ([s!"lsl {xr d}, {xr n}, #{sh}"], [])
  | .lsri d n sh => ([s!"lsr {xr d}, {xr n}, #{sh}"], [])
  | .asri d n sh => ([s!"asr {xr d}, {xr n}, #{sh}"], [])
  | .andm d n k => ([s!"and {xr d}, {xr n}, #{2 ^ k - 1}"], [])
  | .ldrb d n off => ([s!"ldrb {wr d}, [{xr n}, #{off}]"], [])
  | .strb t n off => ([s!"strb {wr t}, [{xr n}, #{off}]"], [])
  | .strh t n off => ([s!"strh {wr t}, [{xr n}, #{off}]"], [])
  | .strw t n off => ([s!"str {wr t}, [{xr n}, #{off}]"], [])
  | .vtable t k bytes =>
      ((List.range k).map (fun j => s!"ldr q{(rAdd t j).val}, {lbl}+{16 * j}"),
       [".p2align 4", s!"{lbl}:"] ++ ((List.range k).map fun j => (List.range 16).map (16 * j + ·)).map fun row =>
         ".byte " ++ ", ".intercalate (row.map fun i => hexByte (bytes.getD i 0)))
  | .ld3 t n => ([s!"ld3 {vlist t 3}, [{xr n}], #48"], [])
  | .ld4 t n => ([s!"ld4 {vlist t 4}, [{xr n}], #64"], [])
  | .st3 t n => ([s!"st3 {vlist t 3}, [{xr n}], #48"], [])
  | .st4 t n => ([s!"st4 {vlist t 4}, [{xr n}], #64"], [])
  | .movi d imm => ([s!"movi {vb d}, #{imm.toNat}"], [])
  | .ushr d n sh => ([s!"ushr {vb d}, {vb n}, #{sh}"], [])
  | .shl d n sh => ([s!"shl {vb d}, {vb n}, #{sh}"], [])
  | .vand d n m => ([s!"and {vb d}, {vb n}, {vb m}"], [])
  | .vorr d n m => ([s!"orr {vb d}, {vb n}, {vb m}"], [])
  | .vsub d n m => ([s!"sub {vb d}, {vb n}, {vb m}"], [])
  | .tbl4 d t m => ([s!"tbl {vb d}, {vlist t 4}, {vb m}"], [])
  | .tbx4 d t m => ([s!"tbx {vb d}, {vlist t 4}, {vb m}"], [])
  | .umaxv d n => ([s!"umaxv b{d.val}, {vb n}"], [])
  | .umov d n => ([s!"umov {wr d}, v{n.val}.b[0]"], [])
  | .ldrq t n => ([s!"ldr q{t.val}, [{xr n}]"], [])
  | .strq t n => ([s!"str q{t.val}, [{xr n}]"], [])
  | .ushl d n m => ([s!"ushl {vb d}, {vb n}, {vb m}"], [])
  | .insw d n => ([s!"movi {vb d}, #0", s!"ins v{d.val}.s[0], {wr n}"], [])
  | .umovw d n => ([s!"umov {wr d}, v{n.val}.s[0]"], [])
  | .mrsDit d => ([s!"mrs {xr d}, S3_3_C4_C2_5"], [])
  -- The portable speculation barrier works even when FEAT_SB is absent.
  | .ditSet true => ([".inst 0xd503415f // msr DIT, #1", "dsb nsh", "isb"], [])
  | .ditSet false => ([".inst 0xd503405f // msr DIT, #0"], [])

/-- Branch to `target` when the condition is false. -/
def branchUnless (c : Cond) (target : String) : List String :=
  match c with
  | .geu r imm => [s!"cmp {xr r}, #{imm}", s!"b.lo {target}"]
  | .eqi r imm => [s!"cmp {xr r}, #{imm}", s!"b.ne {target}"]
  | .aligned4 r => [s!"tst {xr r}, #3", s!"b.ne {target}"]

def branchIf (c : Cond) (target : String) : List String :=
  match c with
  | .geu r imm => [s!"cmp {xr r}, #{imm}", s!"b.hs {target}"]
  | .eqi r imm => [s!"cmp {xr r}, #{imm}", s!"b.eq {target}"]
  | .aligned4 r => [s!"tst {xr r}, #3", s!"b.eq {target}"]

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
      emit (branchUnless c le); printProg pfx p; emit [s!"b {lend}", s!"{le}:"]
      printProg pfx q; emit [s!"{lend}:"]
  | .while c b => do
      let lbody ← fresh pfx; let ltest ← fresh pfx
      emit [s!"b {ltest}", ".p2align 4", s!"{lbody}:"]; printProg pfx b
      emit [s!"{ltest}:"]; emit (branchIf c lbody)

/-- `bti c` marks the entry as a branch target for systems that enforce BTI. It is
    a hint, so older CPUs ignore it. -/
def printFunction (name : String) (p : P) : String :=
  let (_, st) := (printProg name p).run {}
  let indent (l : String) := if l.endsWith ":" || l.startsWith "." then l else "    " ++ l
  "\n".intercalate (
    [ ".text", ".p2align 4", s!".globl SYM({name})", s!"HIDDEN(SYM({name}))", s!"TYPE(SYM({name}))",
      s!"SYM({name}):", "    hint #34 // bti c" ] ++
    st.text.map indent ++ ["    ret"] ++ st.data ++ [s!"SIZE(SYM({name}))", ""])

end VB64.Arm
