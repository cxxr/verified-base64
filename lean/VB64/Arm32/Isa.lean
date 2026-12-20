import VB64.Machine
import VB64.Arm32.Mem

/-
  ARMv7-A (A32 encoding) + NEON subset model and printer (TRUSTED).

  Core registers r0..r15 are 32-bit; the model only writes the ones its
  instructions name (the code never names sp, lr or pc). NEON is modeled as
  the 32 doubleword registers d0..d31, each 8 byte lanes; nothing here uses
  `q` registers. Memory is a 32-bit byte-addressed space; observed addresses
  are zero-extended to the 64 bits of `Obs.addr`.
-/

namespace VB64.Arm32

abbrev CReg := Fin 16
abbrev DReg := Fin 32
abbrev D := Fin 8 → Byte

structure State where
  r : CReg → BitVec 32
  d : DReg → D
  mem : Mem32

inductive Instr where
  /-- `add rd, rn, #imm` -/
  | addi (d n : CReg) (imm : Nat)
  /-- `sub rd, rn, #imm` -/
  | subi (d n : CReg) (imm : Nat)
  /-- `rsb rd, rn, #imm` (imm − rn) -/
  | rsbi (d n : CReg) (imm : Nat)
  | add (d n m : CReg)
  | sub (d n m : CReg)
  | orr (d n m : CReg)
  /-- `asr rd, rn, #sh` -/
  | asri (d n : CReg) (sh : Nat)
  /-- Load `k` d registers starting at `t` from a read-only table (`vldr`
      from a PC-relative literal pool). -/
  | vtable (t : DReg) (k : Nat) (bytes : List Byte)
  /-- `vld{k}.8 {dt, …, dt+k-1}, [rn]!`: 8 structures of `k` bytes. -/
  | vld (k : Nat) (t : DReg) (n : CReg)
  /-- `vst{k}.8 {dt, …, dt+k-1}, [rn]!` -/
  | vst (k : Nat) (t : DReg) (n : CReg)
  /-- `vld{k}.8 {dt[0], …, dt+k-1[0]}, [rn]!`: one structure into lane 0. -/
  | vldl (k : Nat) (t : DReg) (n : CReg)
  /-- `vst{k}.8 {dt[0], …, dt+k-1[0]}, [rn]!` -/
  | vstl (k : Nat) (t : DReg) (n : CReg)
  /-- `vmov.i8 dd, #imm` -/
  | vmovi (d : DReg) (imm : Byte)
  /-- `vshr.u8 dd, dn, #sh` -/
  | vshr (d n : DReg) (sh : Nat)
  /-- `vshl.i8 dd, dn, #sh` -/
  | vshl (d n : DReg) (sh : Nat)
  | vand (d n m : DReg)
  | vorr (d n m : DReg)
  /-- `vbic dd, dn, dm` (dn AND NOT dm) -/
  | vbic (d n m : DReg)
  /-- `vsub.i8` -/
  | vsub (d n m : DReg)
  /-- `vceq.i8`: all ones where equal -/
  | vceq (d n m : DReg)
  /-- `vtst.8`: all ones where `dn AND dm` is non-zero -/
  | vtst (d n m : DReg)
  /-- `vtbl.8 dd, {dt, dt+1, dt+2, dt+3}, dm` -/
  | vtbl4 (d t m : DReg)
  /-- `vtbx.8 dd, {dt, dt+1, dt+2, dt+3}, dm` -/
  | vtbx4 (d t m : DReg)
  /-- `vmov.s8 rd, dn[0]` -/
  | vmovs (d : CReg) (n : DReg)
  /-- `vmov rlo, rhi, dn` -/
  | vmovrr (lo hi : CReg) (n : DReg)

inductive Cond where
  /-- unsigned `rr ≥ imm` -/
  | geu (r : CReg) (imm : Nat)
  | eqi (r : CReg) (imm : Nat)
  /-- `rr mod 4 = 0` -/
  | aligned4 (r : CReg)

def State.setR (s : State) (d : CReg) (val : BitVec 32) : State :=
  { s with r := fun r => if r = d then val else s.r r }

def State.setD (s : State) (d : DReg) (val : D) : State :=
  { s with d := fun r => if r = d then val else s.d r }

def dAdd (t : DReg) (j : Nat) : DReg := t + Fin.ofNat 32 j

def lane (f : Byte → Byte → Byte) (a b : D) : D := fun i => f (a i) (b i)

def mask (b : Bool) : Byte := if b then 0xFF else 0

/-- Lane lookup in a 32-byte table held in four d registers. -/
def tbl32 (t0 t1 t2 t3 : D) (idx : Byte) (dflt : Byte) : Byte :=
  if h : idx.toNat < 32 then
    let k := idx.toNat
    let reg := if k < 8 then t0 else if k < 16 then t1 else if k < 24 then t2 else t3
    reg ⟨k % 8, Nat.mod_lt _ (by decide)⟩
  else dflt

/-- Bytes `8*j .. 8*j+7` of a table as a d register (zero beyond its end). -/
def tableReg (bytes : List Byte) (j : Nat) : D := fun i => bytes.getD (8 * j + i.val) 0

def State.setDs (s : State) (t : DReg) : List D → State
  | [] => s
  | val :: vals => (s.setD t val).setDs (dAdd t 1) vals

/-- Address of byte `i` past `a` (32-bit wraparound). -/
def at32 (a : BitVec 32) (i : Nat) : BitVec 32 := a + BitVec.ofNat 32 i

/-- `vld{k}.8` of 8 structures: lane `i` of register `j` is byte `k*i + j`. -/
def ldN (s : State) (k : Nat) (t : DReg) (n : CReg) : State :=
  let base := s.r n
  let regs := List.ofFn (n := k) fun j => (fun i : Fin 8 => s.mem (at32 base (k * i.val + j.val)))
  (s.setDs t regs).setR n (at32 base (8 * k))

def stN (s : State) (k : Nat) (t : DReg) (n : CReg) : State :=
  let base := s.r n
  let bytes := List.ofFn (n := 8 * k) fun p =>
    s.d (dAdd t (p.val % k)) ⟨(p.val / k) % 8, Nat.mod_lt _ (by decide)⟩
  ({ s with mem := s.mem.write base bytes }).setR n (at32 base (8 * k))

/-- Single-structure load into lane 0 of `k` registers (other lanes kept). -/
def ldL (s : State) (k : Nat) (t : DReg) (n : CReg) : State :=
  let base := s.r n
  let regs := List.ofFn (n := k) fun j =>
    (fun i : Fin 8 => if i.val = 0 then s.mem (at32 base j.val) else s.d (dAdd t j.val) i)
  (s.setDs t regs).setR n (at32 base k)

def stL (s : State) (k : Nat) (t : DReg) (n : CReg) : State :=
  let base := s.r n
  let bytes := List.ofFn (n := k) fun j => s.d (dAdd t j.val) 0
  ({ s with mem := s.mem.write base bytes }).setR n (at32 base k)

/-- Little-endian 32-bit word `k` (0 or 1) of a d register. -/
def dWord (v : D) (k : Nat) : BitVec 32 :=
  let b (j : Nat) : Byte := v ⟨(4 * k + j) % 8, Nat.mod_lt _ (by decide)⟩
  b 3 ++ b 2 ++ b 1 ++ b 0

def step : Instr → State → State
  | .addi d n imm, s => s.setR d (s.r n + BitVec.ofNat 32 imm)
  | .subi d n imm, s => s.setR d (s.r n - BitVec.ofNat 32 imm)
  | .rsbi d n imm, s => s.setR d (BitVec.ofNat 32 imm - s.r n)
  | .add d n m, s => s.setR d (s.r n + s.r m)
  | .sub d n m, s => s.setR d (s.r n - s.r m)
  | .orr d n m, s => s.setR d (s.r n ||| s.r m)
  | .asri d n sh, s => s.setR d ((s.r n).sshiftRight sh)
  | .vtable t k bytes, s => s.setDs t (List.ofFn (n := k) fun j => tableReg bytes j.val)
  | .vld k t n, s => ldN s k t n
  | .vst k t n, s => stN s k t n
  | .vldl k t n, s => ldL s k t n
  | .vstl k t n, s => stL s k t n
  | .vmovi d imm, s => s.setD d (fun _ => imm)
  | .vshr d n sh, s => s.setD d (fun i => s.d n i >>> sh)
  | .vshl d n sh, s => s.setD d (fun i => s.d n i <<< sh)
  | .vand d n m, s => s.setD d (lane (· &&& ·) (s.d n) (s.d m))
  | .vorr d n m, s => s.setD d (lane (· ||| ·) (s.d n) (s.d m))
  | .vbic d n m, s => s.setD d (lane (fun a b => a &&& ~~~b) (s.d n) (s.d m))
  | .vsub d n m, s => s.setD d (lane (· - ·) (s.d n) (s.d m))
  | .vceq d n m, s => s.setD d (lane (fun a b => mask (a == b)) (s.d n) (s.d m))
  | .vtst d n m, s => s.setD d (lane (fun a b => mask ((a &&& b) != 0)) (s.d n) (s.d m))
  | .vtbl4 d t m, s =>
      let r (j : Nat) := s.d (dAdd t j)
      s.setD d (fun i => tbl32 (r 0) (r 1) (r 2) (r 3) (s.d m i) 0)
  | .vtbx4 d t m, s =>
      let r (j : Nat) := s.d (dAdd t j)
      s.setD d (fun i => tbl32 (r 0) (r 1) (r 2) (r 3) (s.d m i) (s.d d i))
  | .vmovs d n, s => s.setR d ((s.d n 0).signExtend 32)
  | .vmovrr lo hi n, s => (s.setR lo (dWord (s.d n) 0)).setR hi (dWord (s.d n) 1)

def leak : Instr → State → List Obs
  | .vld _ _ n, s | .vst _ _ n, s | .vldl _ _ n, s | .vstl _ _ n, s => [.addr ((s.r n).setWidth 64)]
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

/-! ## Printer -/

def rr (r : CReg) : String := s!"r{r.val}"
def dr (r : DReg) : String := s!"d{r.val}"
def dlist (t : DReg) (k : Nat) : String :=
  "{" ++ ", ".intercalate ((List.range k).map fun j => dr (dAdd t j)) ++ "}"
def dlanes (t : DReg) (k : Nat) : String :=
  "{" ++ ", ".intercalate ((List.range k).map fun j => dr (dAdd t j) ++ "[0]") ++ "}"

def hexByte (b : Byte) : String := s!"0x{String.ofList (Nat.toDigits 16 b.toNat)}"

/-- Returns the instruction text and any read-only data it needs. -/
def printInstr (lbl : String) : Instr → List String × List String
  | .addi d n imm => ([s!"add {rr d}, {rr n}, #{imm}"], [])
  | .subi d n imm => ([s!"sub {rr d}, {rr n}, #{imm}"], [])
  | .rsbi d n imm => ([s!"rsb {rr d}, {rr n}, #{imm}"], [])
  | .add d n m => ([s!"add {rr d}, {rr n}, {rr m}"], [])
  | .sub d n m => ([s!"sub {rr d}, {rr n}, {rr m}"], [])
  | .orr d n m => ([s!"orr {rr d}, {rr n}, {rr m}"], [])
  | .asri d n sh => ([s!"asr {rr d}, {rr n}, #{sh}"], [])
  | .vtable t k bytes =>
      ((List.range k).map (fun j => s!"vldr {dr (dAdd t j)}, {lbl}+{8 * j}"),
       [".p2align 3", s!"{lbl}:"] ++ ((List.range k).map fun j => (List.range 8).map (8 * j + ·)).map fun row =>
         ".byte " ++ ", ".intercalate (row.map fun i => hexByte (bytes.getD i 0)))
  | .vld k t n => ([s!"vld{k}.8 {dlist t k}, [{rr n}]!"], [])
  | .vst k t n => ([s!"vst{k}.8 {dlist t k}, [{rr n}]!"], [])
  | .vldl k t n => ([s!"vld{k}.8 {dlanes t k}, [{rr n}]!"], [])
  | .vstl k t n => ([s!"vst{k}.8 {dlanes t k}, [{rr n}]!"], [])
  | .vmovi d imm => ([s!"vmov.i8 {dr d}, #{imm.toNat}"], [])
  | .vshr d n sh => ([s!"vshr.u8 {dr d}, {dr n}, #{sh}"], [])
  | .vshl d n sh => ([s!"vshl.i8 {dr d}, {dr n}, #{sh}"], [])
  | .vand d n m => ([s!"vand {dr d}, {dr n}, {dr m}"], [])
  | .vorr d n m => ([s!"vorr {dr d}, {dr n}, {dr m}"], [])
  | .vbic d n m => ([s!"vbic {dr d}, {dr n}, {dr m}"], [])
  | .vsub d n m => ([s!"vsub.i8 {dr d}, {dr n}, {dr m}"], [])
  | .vceq d n m => ([s!"vceq.i8 {dr d}, {dr n}, {dr m}"], [])
  | .vtst d n m => ([s!"vtst.8 {dr d}, {dr n}, {dr m}"], [])
  | .vtbl4 d t m => ([s!"vtbl.8 {dr d}, {dlist t 4}, {dr m}"], [])
  | .vtbx4 d t m => ([s!"vtbx.8 {dr d}, {dlist t 4}, {dr m}"], [])
  | .vmovs d n => ([s!"vmov.s8 {rr d}, {dr n}[0]"], [])
  | .vmovrr lo hi n => ([s!"vmov {rr lo}, {rr hi}, {dr n}"], [])

/-- Branch to `target` when the condition is false. -/
def branchUnless (c : Cond) (target : String) : List String :=
  match c with
  | .geu r imm => [s!"cmp {rr r}, #{imm}", s!"blo {target}"]
  | .eqi r imm => [s!"cmp {rr r}, #{imm}", s!"bne {target}"]
  | .aligned4 r => [s!"tst {rr r}, #3", s!"bne {target}"]

def branchIf (c : Cond) (target : String) : List String :=
  match c with
  | .geu r imm => [s!"cmp {rr r}, #{imm}", s!"bhs {target}"]
  | .eqi r imm => [s!"cmp {rr r}, #{imm}", s!"beq {target}"]
  | .aligned4 r => [s!"tst {rr r}, #3", s!"beq {target}"]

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

def printFunction (name : String) (p : P) : String :=
  let (_, st) := (printProg name p).run {}
  let indent (l : String) := if l.endsWith ":" || l.startsWith "." then l else "    " ++ l
  "\n".intercalate (
    [ ".text", ".p2align 4", s!".globl SYM({name})", s!"HIDDEN(SYM({name}))", s!"TYPE(SYM({name}))",
      s!"SYM({name}):" ] ++
    st.text.map indent ++ ["    bx lr"] ++ st.data ++ [s!"SIZE(SYM({name}))", ""])

end VB64.Arm32
