import VB64.X86.Vec

/-! # x86-64 encode: block lemmas -/

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace VB64.X86
open Instr

variable [A : Alphabet]

/-! ## Scalar: one sextet -/

/-- What `encMap` computes from a sextet in rcx. -/
def encX (w : BitVec 64) : BitVec 64 :=
  w + (((25 - w).sshiftRight 63 &&& 6) - ((51 - w).sshiftRight 63 &&& 75) -
    ((61 - w).sshiftRight 63 &&& BitVec.ofNat 64 (58 - char62)) +
    ((62 - w).sshiftRight 63 &&& BitVec.ofNat 64 (char63 - char62 - 1))) + 65

theorem enc6_eq_encX : ∀ v : BitVec 6, enc6 v = (encX (v.setWidth 64)).extractLsb' 0 8 := by decide_alphabet

theorem encMap_rcx (s : State) : (isa.runBlock encMap s).r rcx = encX (s.r rcx) := by
  simp only [encMap]; rsimp; simp only [rcx, r10, r11]
  simp [encX]

def sextetPre (k : Nat) : List Instr := [ mov rcx rax, shri rcx (18 - 6 * k), andi rcx 63 ] ++ encMap

theorem encSextet_split (k : Nat) : encSextet k = sextetPre k ++ [stb rdi k rcx] := by
  simp [encSextet, sextetPre]

theorem sextetPre_rcx (s : State) (k : Nat) :
    (isa.runBlock (sextetPre k) s).r rcx = encX ((s.r rax >>> (18 - 6 * k)) &&& 63) := by
  rw [sextetPre, Isa.runBlock_append, encMap_rcx]
  congr 1

theorem encSextet_r (s : State) (k : Nat) (r : Reg) (hr : r ∉ [rcx, r10, r11]) :
    (isa.runBlock (encSextet k) s).r r = s.r r :=
  r_block _ (by simp [encSextet, encMap, rIn, writesR, rcx, r10, r11]) s r hr

theorem encSextet_x (s : State) (k : Nat) : (isa.runBlock (encSextet k) s).x = s.x :=
  x_block_all (by simp [encSextet, encMap, xIn, writesX]) s

theorem encSextet_mem (s : State) (k : Nat) :
    (isa.runBlock (encSextet k) s).mem =
      s.mem.write (s.r rdi + BitVec.ofNat 64 k) [enc6 ((s.r rax >>> (18 - 6 * k)).setWidth 6)] := by
  rw [encSextet_split, Isa.runBlock_append]
  have h := sextetPre_rcx s k
  have hm := mem_block (is := sextetPre k) (by simp [sextetPre, encMap, noStore]) s
  have h7 := r_block [rcx, r10, r11] (is := sextetPre k)
    (by simp [sextetPre, encMap, rIn, writesR, rcx, r10, r11]) s rdi (by decide)
  generalize isa.runBlock (sextetPre k) s = s1 at h hm h7
  rsimp; simp only [hm, h7, h, leBytes_one]
  rw [enc6_eq_encX]
  congr 4
  generalize s.r rax >>> (18 - 6 * k) = x
  bv_decide

/-- Four sextets of rax stored at rdi. -/
def sextets4 : List Instr := encSextet 0 ++ encSextet 1 ++ encSextet 2 ++ encSextet 3

theorem sextets4_r (s : State) (r : Reg) (hr : r ∉ [rcx, r10, r11]) :
    (isa.runBlock sextets4 s).r r = s.r r := by
  rw [sextets4, Isa.runBlock_append, Isa.runBlock_append, Isa.runBlock_append, encSextet_r _ _ r hr,
    encSextet_r _ _ r hr, encSextet_r _ _ r hr, encSextet_r _ _ r hr]

theorem sextets4_x (s : State) : (isa.runBlock sextets4 s).x = s.x := by
  rw [sextets4, Isa.runBlock_append, Isa.runBlock_append, Isa.runBlock_append, encSextet_x, encSextet_x,
    encSextet_x, encSextet_x]

theorem sextets4_mem (s : State) :
    (isa.runBlock sextets4 s).mem = s.mem.write (s.r rdi)
      [enc6 ((s.r rax >>> 18).setWidth 6), enc6 ((s.r rax >>> 12).setWidth 6),
       enc6 ((s.r rax >>> 6).setWidth 6), enc6 ((s.r rax).setWidth 6)] := by
  rw [sextets4, Isa.runBlock_append, Isa.runBlock_append, Isa.runBlock_append]
  have r0 := fun r hr => encSextet_r s 0 r hr
  have m0 := encSextet_mem s 0
  generalize isa.runBlock (encSextet 0) s = s1 at r0 m0
  have r1 := fun r hr => encSextet_r s1 1 r hr
  have m1 := encSextet_mem s1 1
  generalize isa.runBlock (encSextet 1) s1 = s2 at r1 m1
  have r2 := fun r hr => encSextet_r s2 2 r hr
  have m2 := encSextet_mem s2 2
  generalize isa.runBlock (encSextet 2) s2 = s3 at r2 m2
  have m3 := encSextet_mem s3 3
  have a1 : s1.r rax = s.r rax := r0 _ (by decide)
  have d1 : s1.r rdi = s.r rdi := r0 _ (by decide)
  have a2 : s2.r rax = s.r rax := by rw [r1 _ (by decide), a1]
  have d2 : s2.r rdi = s.r rdi := by rw [r1 _ (by decide), d1]
  have a3 : s3.r rax = s.r rax := by rw [r2 _ (by decide), a2]
  have d3 : s3.r rdi = s.r rdi := by rw [r2 _ (by decide), d2]
  rw [m3, a3, d3, m2, a2, d2, m1, a1, d1, m0, add_ofNat_zero, write4]
  simp

/-! ## Scalar blocks -/

abbrev ib (s : State) (k : Nat) : Byte := s.mem (s.r rsi + BitVec.ofNat 64 k)

/-- What every encode block does, in terms of a chunk of `c` input bytes. -/
structure EncStep (c : Nat) (s s' : State) : Prop where
  mem : s'.mem = s.mem.write (s.r rdi) (VB64.encode (s.mem.read (s.r rsi) c))
  rdi : s'.r rdi = s.r rdi + BitVec.ofNat 64 ((c + 2) / 3 * 4)
  rsi : s'.r rsi = s.r rsi + BitVec.ofNat 64 c
  rdx : s'.r rdx = s.r rdx - BitVec.ofNat 64 c
  r8 : s'.r r8 = s.r r8
  xk : ∀ k : X, 7 ≤ k.val → s'.x k = s.x k

/-- The tails write one final group and leave rsi, rdx alone. -/
structure TailStep (pad : Bool) (c : Nat) (s s' : State) : Prop where
  mem : s'.mem = s.mem.write (s.r rdi) (enc pad (s.mem.read (s.r rsi) c))
  rdi : s'.r rdi = s.r rdi + BitVec.ofNat 64 (encCap pad c)
  r8 : s'.r r8 = s.r r8
  xk : ∀ k : X, 7 ≤ k.val → s'.x k = s.x k

def load3 : List Instr :=
  [ ldb rax rsi 0, shli rax 16, ldb rcx rsi 1, shli rcx 8, or rax rcx, ldb rcx rsi 2, or rax rcx ]
def load2 : List Instr := [ ldb rax rsi 0, shli rax 16, ldb rcx rsi 1, shli rcx 8, or rax rcx ]
def load1 : List Instr := [ ldb rax rsi 0, shli rax 16 ]

theorem load3_rax (s : State) : (isa.runBlock load3 s).r rax =
    ((ib s 0).zeroExtend 64 <<< 16) ||| ((ib s 1).zeroExtend 64 <<< 8) ||| (ib s 2).zeroExtend 64 := by
  simp only [load3]; rsimp; simp [rax, rcx, rsi, ib]
theorem load2_rax (s : State) : (isa.runBlock load2 s).r rax =
    ((ib s 0).zeroExtend 64 <<< 16) ||| ((ib s 1).zeroExtend 64 <<< 8) := by
  simp only [load2]; rsimp; simp [rax, rcx, rsi, ib]
theorem load1_rax (s : State) : (isa.runBlock load1 s).r rax = (ib s 0).zeroExtend 64 <<< 16 := by
  simp only [load1]; rsimp; simp [rax, rcx, rsi, ib]

theorem Mem.read3 (m : Mem) (a : BitVec 64) :
    m.read a 3 = [m (a + BitVec.ofNat 64 0), m (a + BitVec.ofNat 64 1), m (a + BitVec.ofNat 64 2)] := by
  simp [Mem.read, List.ofFn_succ]
theorem Mem.read2 (m : Mem) (a : BitVec 64) :
    m.read a 2 = [m (a + BitVec.ofNat 64 0), m (a + BitVec.ofNat 64 1)] := by
  simp [Mem.read, List.ofFn_succ]
theorem Mem.read1 (m : Mem) (a : BitVec 64) : m.read a 1 = [m (a + BitVec.ofNat 64 0)] := by
  simp [Mem.read, List.ofFn_succ]

theorem padChar_eq : padChar = 61 := by decide

theorem encScalarBody_eq : encScalarBody = load3 ++ sextets4 ++ [addi rdi 4, addi rsi 3, subi rdx 3] := by
  simp [encScalarBody, load3, sextets4]

macro "frame_tac" : tactic => `(tactic| first
  | decide
  | simp [rIn, xIn, writesR, writesX, noStore, load3, load2, load1, rax, rcx, rdx, rsi, rdi, r8, r10, r11])

theorem group3 (a b c : Byte) :
    let w := (a.zeroExtend 64 <<< 16) ||| (b.zeroExtend 64 <<< 8) ||| c.zeroExtend 64
    [enc6 ((w >>> 18).setWidth 6), enc6 ((w >>> 12).setWidth 6), enc6 ((w >>> 6).setWidth 6),
      enc6 (w.setWidth 6)] = VB64.encode [a, b, c] := by
  simp only [VB64.encode, encodeGroup, sextets, group, List.append_nil, List.cons.injEq, and_true]
  exact ⟨congrArg enc6 (by bv_decide), congrArg enc6 (by bv_decide), congrArg enc6 (by bv_decide),
    congrArg enc6 (by bv_decide)⟩

theorem group2 (a b : Byte) :
    [enc6 ((((a.zeroExtend 64 <<< 16) ||| (b.zeroExtend 64 <<< 8)) >>> 18).setWidth 6),
     enc6 ((((a.zeroExtend 64 <<< 16) ||| (b.zeroExtend 64 <<< 8)) >>> 12).setWidth 6),
     enc6 ((((a.zeroExtend 64 <<< 16) ||| (b.zeroExtend 64 <<< 8)) >>> 6).setWidth 6),
      61] = VB64.encode [a, b] := by
  simp only [VB64.encode, encodeGroup, sextets, group, padChar_eq, List.take_succ_cons, List.take_zero,
    List.cons_append, List.nil_append, List.cons.injEq, and_true]
  exact ⟨congrArg enc6 (by bv_decide), congrArg enc6 (by bv_decide), congrArg enc6 (by bv_decide)⟩

theorem group1 (a : Byte) :
    [enc6 ((a.zeroExtend 64 <<< 16 >>> 18).setWidth 6), enc6 ((a.zeroExtend 64 <<< 16 >>> 12).setWidth 6),
      61, 61] = VB64.encode [a] := by
  simp only [VB64.encode, encodeGroup, sextets, group, padChar_eq, List.take_succ_cons, List.take_zero,
    List.cons_append, List.nil_append, List.cons.injEq, and_true]
  exact ⟨congrArg enc6 (by bv_decide), congrArg enc6 (by bv_decide)⟩

theorem leBytes_61 : leBytes (61 : BitVec 64) 1 = [61] := by decide

theorem scalar_step (s : State) : EncStep 3 s (isa.runBlock encScalarBody s) := by
  rw [encScalarBody_eq, Isa.runBlock_append, Isa.runBlock_append]
  have l0 := load3_rax s
  have lm := mem_block (is := load3) (by frame_tac) s
  have lr := fun r hr => r_block [rax, rcx] (is := load3) (by frame_tac) s r hr
  have lx := x_block_all (is := load3) (by frame_tac) s
  generalize isa.runBlock load3 s = s1 at l0 lm lr lx
  have m := sextets4_mem s1
  have rr := fun r hr => sextets4_r s1 r hr
  have xx := sextets4_x s1
  generalize isa.runBlock sextets4 s1 = s2 at m rr xx
  have e7 : s2.r 7 = s.r 7 := by rw [rr _ (by decide), lr _ (by decide)]
  have e6 : s2.r 6 = s.r 6 := by rw [rr _ (by decide), lr _ (by decide)]
  have e2 : s2.r 2 = s.r 2 := by rw [rr _ (by decide), lr _ (by decide)]
  have e8 : s2.r 8 = s.r 8 := by rw [rr _ (by decide), lr _ (by decide)]
  have d1 : s1.r rdi = s.r rdi := lr _ (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rsimp
    rw [m, d1, lm, l0, Mem.read3, group3]
  · rsimp; simp [rdi, rsi, rdx, e7]
  · rsimp; simp [rdi, rsi, rdx, e6]
  · rsimp; simp [rdi, rsi, rdx, e2]
  · rsimp; simp [rdi, rsi, rdx, r8, e8]
  · intro k hk; rsimp; simp [xx, lx]

def tail1Fin : List Instr := [movi rcx 61, stb rdi 2 rcx, stb rdi 3 rcx, addi rdi 4]
def tail2Fin : List Instr := [movi rcx 61, stb rdi 3 rcx, addi rdi 4]

theorem tail1Fin_mem (t : State) : (isa.runBlock tail1Fin t).mem =
    (t.mem.write (t.r rdi + BitVec.ofNat 64 2) [61]).write (t.r rdi + BitVec.ofNat 64 3) [61] := by
  simp only [tail1Fin]; rsimp; simp [rdi, rcx, leBytes_one]
theorem tail1Fin_rdi (t : State) : (isa.runBlock tail1Fin t).r rdi = t.r rdi + BitVec.ofNat 64 4 := by
  simp only [tail1Fin]; rsimp; simp [rdi, rcx]
theorem tail2Fin_mem (t : State) : (isa.runBlock tail2Fin t).mem =
    t.mem.write (t.r rdi + BitVec.ofNat 64 3) [61] := by
  simp only [tail2Fin]; rsimp; simp [rdi, rcx, leBytes_one]
theorem tail2Fin_rdi (t : State) : (isa.runBlock tail2Fin t).r rdi = t.r rdi + BitVec.ofNat 64 4 := by
  simp only [tail2Fin]; rsimp; simp [rdi, rcx]

def sextets2 : List Instr := encSextet 0 ++ encSextet 1
def sextets3 : List Instr := encSextet 0 ++ encSextet 1 ++ encSextet 2

theorem sextets2_r (s : State) (r : Reg) (hr : r ∉ [rcx, r10, r11]) :
    (isa.runBlock sextets2 s).r r = s.r r := by
  rw [sextets2, Isa.runBlock_append, encSextet_r _ _ r hr, encSextet_r _ _ r hr]

theorem sextets2_x (s : State) : (isa.runBlock sextets2 s).x = s.x := by
  rw [sextets2, Isa.runBlock_append, encSextet_x, encSextet_x]

theorem sextets2_mem (s : State) :
    (isa.runBlock sextets2 s).mem = s.mem.write (s.r rdi)
      [enc6 ((s.r rax >>> 18).setWidth 6), enc6 ((s.r rax >>> 12).setWidth 6)] := by
  rw [sextets2, Isa.runBlock_append]
  have r0 := fun r hr => encSextet_r s 0 r hr
  have m0 := encSextet_mem s 0
  generalize isa.runBlock (encSextet 0) s = s1 at r0 m0
  have m1 := encSextet_mem s1 1
  have a1 : s1.r rax = s.r rax := r0 _ (by decide)
  have d1 : s1.r rdi = s.r rdi := r0 _ (by decide)
  rw [m1, a1, d1, m0, add_ofNat_zero, write2]

theorem sextets3_r (s : State) (r : Reg) (hr : r ∉ [rcx, r10, r11]) :
    (isa.runBlock sextets3 s).r r = s.r r := by
  rw [sextets3, Isa.runBlock_append, Isa.runBlock_append, encSextet_r _ _ r hr,
    encSextet_r _ _ r hr, encSextet_r _ _ r hr]

theorem sextets3_x (s : State) : (isa.runBlock sextets3 s).x = s.x := by
  rw [sextets3, Isa.runBlock_append, Isa.runBlock_append, encSextet_x, encSextet_x, encSextet_x]

theorem sextets3_mem (s : State) :
    (isa.runBlock sextets3 s).mem = s.mem.write (s.r rdi)
      [enc6 ((s.r rax >>> 18).setWidth 6), enc6 ((s.r rax >>> 12).setWidth 6),
       enc6 ((s.r rax >>> 6).setWidth 6)] := by
  rw [sextets3, Isa.runBlock_append, Isa.runBlock_append]
  have r0 := fun r hr => encSextet_r s 0 r hr
  have m0 := encSextet_mem s 0
  generalize isa.runBlock (encSextet 0) s = s1 at r0 m0
  have r1 := fun r hr => encSextet_r s1 1 r hr
  have m1 := encSextet_mem s1 1
  generalize isa.runBlock (encSextet 1) s1 = s2 at r1 m1
  have m2 := encSextet_mem s2 2
  have a1 : s1.r rax = s.r rax := r0 _ (by decide)
  have d1 : s1.r rdi = s.r rdi := r0 _ (by decide)
  have a2 : s2.r rax = s.r rax := by rw [r1 _ (by decide), a1]
  have d2 : s2.r rdi = s.r rdi := by rw [r1 _ (by decide), d1]
  rw [m2, a2, d2, m1, a1, d1, m0, add_ofNat_zero, write3]

theorem encTail1_eq : encTail1 = load1 ++ sextets2 ++ tail1Fin := by
  simp [encTail1, load1, sextets2, tail1Fin]
theorem encTail2_eq : encTail2 = load2 ++ sextets3 ++ tail2Fin := by
  simp [encTail2, load2, sextets3, tail2Fin]

theorem tail1_step (s : State) : TailStep true 1 s (isa.runBlock encTail1 s) := by
  rw [encTail1_eq, Isa.runBlock_append, Isa.runBlock_append]
  have l0 := load1_rax s
  have lm := mem_block (is := load1) (by frame_tac) s
  have lr := fun r hr => r_block [rax, rcx] (is := load1) (by frame_tac) s r hr
  have lx := x_block_all (is := load1) (by frame_tac) s
  generalize isa.runBlock load1 s = s1 at l0 lm lr lx
  have m := sextets2_mem s1
  have rr := fun r hr => sextets2_r s1 r hr
  have xx := sextets2_x s1
  generalize isa.runBlock sextets2 s1 = s2 at m rr xx
  have e7 : s2.r rdi = s.r rdi := by rw [rr _ (by decide), lr _ (by decide)]
  have e8 : s2.r r8 = s.r r8 := by rw [rr _ (by decide), lr _ (by decide)]
  have d1 : s1.r rdi = s.r rdi := lr _ (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · show _ = s.mem.write (s.r rdi) (VB64.encode _)
    rw [tail1Fin_mem, e7, m, d1, lm, l0, Mem.read1, write_snoc _ _ _ _ 2 rfl (by simp),
      write_snoc _ _ _ _ 3 rfl (by simp), add_ofNat_zero, ← group1]
    simp only [ib, add_ofNat_zero, List.cons_append, List.nil_append]
  · rw [tail1Fin_rdi, e7]; rfl
  · rw [r_block [rcx, rdi] (is := tail1Fin) (by decide) _ _ (by decide), e8]
  · intro k hk; rw [x_block_all (is := tail1Fin) (by decide), xx, lx]

theorem tail2_step (s : State) : TailStep true 2 s (isa.runBlock encTail2 s) := by
  rw [encTail2_eq, Isa.runBlock_append, Isa.runBlock_append]
  have l0 := load2_rax s
  have lm := mem_block (is := load2) (by frame_tac) s
  have lr := fun r hr => r_block [rax, rcx] (is := load2) (by frame_tac) s r hr
  have lx := x_block_all (is := load2) (by frame_tac) s
  generalize isa.runBlock load2 s = s1 at l0 lm lr lx
  have m := sextets3_mem s1
  have rr := fun r hr => sextets3_r s1 r hr
  have xx := sextets3_x s1
  generalize isa.runBlock sextets3 s1 = s2 at m rr xx
  have e7 : s2.r rdi = s.r rdi := by rw [rr _ (by decide), lr _ (by decide)]
  have e8 : s2.r r8 = s.r r8 := by rw [rr _ (by decide), lr _ (by decide)]
  have d1 : s1.r rdi = s.r rdi := lr _ (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · show _ = s.mem.write (s.r rdi) (VB64.encode _)
    rw [tail2Fin_mem, e7, m, d1, lm, l0, Mem.read2, write_snoc _ _ _ _ 3 rfl (by simp),
      add_ofNat_zero, ← group2]
    simp only [ib, add_ofNat_zero, List.cons_append, List.nil_append]
  · rw [tail2Fin_rdi, e7]; rfl
  · rw [r_block [rcx, rdi] (is := tail2Fin) (by decide) _ _ (by decide), e8]
  · intro k hk; rw [x_block_all (is := tail2Fin) (by decide), xx, lx]

/-! ### Without padding -/

theorem encTail1Raw_eq : encTail1Raw = load1 ++ sextets2 ++ [addi rdi 2] := by
  simp [encTail1Raw, load1, sextets2]
theorem encTail2Raw_eq : encTail2Raw = load2 ++ sextets3 ++ [addi rdi 3] := by
  simp [encTail2Raw, load2, sextets3]

theorem addi_rdi (k : Nat) (t : State) : (isa.runBlock [addi rdi k] t).r rdi = t.r rdi + BitVec.ofNat 64 k := by
  rsimp; simp [rdi]

theorem raw2 (a b : Byte) :
    [enc6 ((((a.zeroExtend 64 <<< 16) ||| (b.zeroExtend 64 <<< 8)) >>> 18).setWidth 6),
     enc6 ((((a.zeroExtend 64 <<< 16) ||| (b.zeroExtend 64 <<< 8)) >>> 12).setWidth 6),
     enc6 ((((a.zeroExtend 64 <<< 16) ||| (b.zeroExtend 64 <<< 8)) >>> 6).setWidth 6)] =
      VB64.encodeRaw [a, b] := by
  have := group2 a b
  simp only [VB64.encode, encodeGroup, List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append,
    List.cons.injEq] at this
  simp only [VB64.encodeRaw, encodeGroup, List.take_succ_cons, List.take_zero, List.cons.injEq, and_true]
  exact ⟨this.1, this.2.1, this.2.2.1⟩

theorem raw1 (a : Byte) :
    [enc6 ((a.zeroExtend 64 <<< 16 >>> 18).setWidth 6), enc6 ((a.zeroExtend 64 <<< 16 >>> 12).setWidth 6)] =
      VB64.encodeRaw [a] := by
  have := group1 a
  simp only [VB64.encode, encodeGroup, List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append,
    List.cons.injEq] at this
  simp only [VB64.encodeRaw, encodeGroup, List.take_succ_cons, List.take_zero, List.cons.injEq, and_true]
  exact ⟨this.1, this.2.1⟩

theorem raw1_step (s : State) : TailStep false 1 s (isa.runBlock encTail1Raw s) := by
  rw [encTail1Raw_eq, Isa.runBlock_append, Isa.runBlock_append]
  have l0 := load1_rax s
  have lm := mem_block (is := load1) (by frame_tac) s
  have lr := fun r hr => r_block [rax, rcx] (is := load1) (by frame_tac) s r hr
  have lx := x_block_all (is := load1) (by frame_tac) s
  generalize isa.runBlock load1 s = s1 at l0 lm lr lx
  have m := sextets2_mem s1
  have rr := fun r hr => sextets2_r s1 r hr
  have xx := sextets2_x s1
  generalize isa.runBlock sextets2 s1 = s2 at m rr xx
  have e7 : s2.r rdi = s.r rdi := by rw [rr _ (by decide), lr _ (by decide)]
  have e8 : s2.r r8 = s.r r8 := by rw [rr _ (by decide), lr _ (by decide)]
  have d1 : s1.r rdi = s.r rdi := lr _ (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · show _ = s.mem.write (s.r rdi) (VB64.encodeRaw _)
    rw [mem_block (is := [addi rdi 2]) (by decide), m, d1, lm, l0, Mem.read1, ← raw1]
  · rw [addi_rdi, e7]; rfl
  · rw [r_block [rdi] (is := [addi rdi 2]) (by decide) _ _ (by decide), e8]
  · intro k hk; rw [x_block_all (is := [addi rdi 2]) (by decide), xx, lx]

theorem raw2_step (s : State) : TailStep false 2 s (isa.runBlock encTail2Raw s) := by
  rw [encTail2Raw_eq, Isa.runBlock_append, Isa.runBlock_append]
  have l0 := load2_rax s
  have lm := mem_block (is := load2) (by frame_tac) s
  have lr := fun r hr => r_block [rax, rcx] (is := load2) (by frame_tac) s r hr
  have lx := x_block_all (is := load2) (by frame_tac) s
  generalize isa.runBlock load2 s = s1 at l0 lm lr lx
  have m := sextets3_mem s1
  have rr := fun r hr => sextets3_r s1 r hr
  have xx := sextets3_x s1
  generalize isa.runBlock sextets3 s1 = s2 at m rr xx
  have e7 : s2.r rdi = s.r rdi := by rw [rr _ (by decide), lr _ (by decide)]
  have e8 : s2.r r8 = s.r r8 := by rw [rr _ (by decide), lr _ (by decide)]
  have d1 : s1.r rdi = s.r rdi := lr _ (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · show _ = s.mem.write (s.r rdi) (VB64.encodeRaw _)
    rw [mem_block (is := [addi rdi 3]) (by decide), m, d1, lm, l0, Mem.read2, ← raw2]
  · rw [addi_rdi, e7]; rfl
  · rw [r_block [rdi] (is := [addi rdi 3]) (by decide) _ _ (by decide), e8]
  · intro k hk; rw [x_block_all (is := [addi rdi 3]) (by decide), xx, lx]

theorem tail_step (pad : Bool) (r : Nat) (hr : r = 1 ∨ r = 2) (s : State) :
    TailStep pad r s (isa.runBlock (encTail pad r) s) := by
  rcases hr with rfl | rfl <;> cases pad
  · exact raw1_step s
  · exact tail1_step s
  · exact raw2_step s
  · exact tail2_step s

/-! ## The SSSE3 block -/

/-- The sextet indices after the multiply stage. -/
def encSx (v : V) : V :=
  lane (· ||| ·)
    (mulloV (lane (· &&& ·) (pshufbV v (vecOf encShuf)) (vecOf (dwords 0x003f03f0))) (vecOf (dwords 0x01000010)))
    (mulhuV (lane (· &&& ·) (pshufbV v (vecOf encShuf)) (vecOf (dwords 0x0fc0fc00))) (vecOf (dwords 0x04000040)))

def sexByte (v : V) (k : Fin 16) : Byte :=
  ((v ⟨3 * (k.val / 4), by omega⟩ ++ v ⟨3 * (k.val / 4) + 1, by omega⟩ ++ v ⟨3 * (k.val / 4) + 2, by omega⟩).extractLsb'
    (18 - 6 * (k.val % 4)) 6).setWidth 8

set_option maxHeartbeats 1000000 in
theorem encSx_lane (v : V) (k : Fin 16) : encSx v k = sexByte v k := by
  obtain ⟨n, hn⟩ := k
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n
  all_goals first
    | omega
    | (simp only [encSx, sexByte, lane, mulhuV, mulloV, ofW16, w16, pshufbV, vecOf_dwords, fin16_val]
       simp (config := {decide := true}) [fin16_val, vecOf_eq, encShuf, bytes16, List.getD_cons_succ,
         List.getD_cons_zero]
       bv_decide)

def lutAt (b : Byte) : Byte := pshufbV (vecOf encLut) (fun _ => b) 0

/-- What the second half of `encSse` does to each lane. -/
def encMapB (a : Byte) : Byte :=
  a + lutAt ((if (51 : Byte) ≤ a then a - 51 else 0) |||
    ((if a.slt 26 then 0xFF else 0) &&& 13))

theorem encMapB_enc6 : ∀ v : BitVec 6, encMapB (v.setWidth 8) = enc6 v := by decide_alphabet

/-- The whole `encSse` data path, written as the instructions compute it. -/
def encCore (v : V) : V :=
  lane (· + ·) (encSx v)
    (pshufbV (vecOf encLut)
      (lane (· ||| ·) (lane (fun a b => if b ≤ a then a - b else 0) (encSx v) (vecOf (splat 51)))
        (lane (· &&& ·) (lane (fun a b => if b.slt a then 0xFF else 0) (vecOf (splat 26)) (encSx v))
          (vecOf (splat 13)))))

theorem encCore_lane (v : V) (k : Fin 16) : encCore v k = encMapB (encSx v k) := by
  simp [encCore, encMapB, lane, lutAt, pshufbV, vecOf_splat]

structure EncRegs (s : State) : Prop where
  c7 : s.x 7 = vecOf encShuf
  c8 : s.x 8 = vecOf (dwords 0x0fc0fc00)
  c9 : s.x 9 = vecOf (dwords 0x04000040)
  c10 : s.x 10 = vecOf (dwords 0x003f03f0)
  c11 : s.x 11 = vecOf (dwords 0x01000010)
  c12 : s.x 12 = vecOf (splat 51)
  c13 : s.x 13 = vecOf (splat 26)
  c14 : s.x 14 = vecOf (splat 13)
  c15 : s.x 15 = vecOf encLut

def encSsePre (off : Nat) (a b c : X) : List Instr := (encSse off a b c).take 17

theorem encSse_split (off : Nat) (a b c : X) :
    encSse off a b c = encSsePre off a b c ++ [storeu rdi (off / 3 * 4) a] := rfl

theorem encSsePre_x (s : State) (hR : EncRegs s) (off : Nat) (a b c : X)
    (h : (a, b, c) = (0, 1, 2) ∨ (a, b, c) = (3, 4, 5)) :
    (isa.runBlock (encSsePre off a b c) s).x a = encCore (loadV s rsi off) := by
  rcases h with h | h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl, rfl⟩ := h <;>
  · simp only [encSsePre, encSse, List.take]
    vsimp
    simp only [hR.c7, hR.c8, hR.c9, hR.c10, hR.c11, hR.c12, hR.c13, hR.c14, hR.c15, encCore, encSx]
    simp (config := {decide := true})

theorem encSse_mem (s : State) (hR : EncRegs s) (off : Nat) (a b c : X)
    (h : (a, b, c) = (0, 1, 2) ∨ (a, b, c) = (3, 4, 5)) :
    (isa.runBlock (encSse off a b c) s).mem =
      s.mem.write (s.r rdi + BitVec.ofNat 64 (off / 3 * 4)) (List.ofFn (encCore (loadV s rsi off))) := by
  rw [encSse_split, Isa.runBlock_append]
  have hx := encSsePre_x s hR off a b c h
  have hm := mem_block (is := encSsePre off a b c) (by simp [encSsePre, encSse, noStore]) s
  have h7 := r_block [] (is := encSsePre off a b c) (by simp [encSsePre, encSse, rIn, writesR]) s rdi
    (by simp)
  generalize isa.runBlock (encSsePre off a b c) s = s1 at hx hm h7
  vsimp
  rw [hm, h7, hx]

theorem encSse_r (s : State) (off : Nat) (a b c : X) (r : Reg) :
    (isa.runBlock (encSse off a b c) s).r r = s.r r :=
  r_block [] (by simp [encSse, rIn, writesR]) s r (by simp)

theorem encSse_x (s : State) (off : Nat) (a b c : X) (r : X) (hr : r ∉ [a, b, c]) :
    (isa.runBlock (encSse off a b c) s).x r = s.x r :=
  x_block [a, b, c] (by simp [encSse, xIn, writesX]) s r hr

theorem encCore_grp (v : V) (i j : Nat) (hi : i < 4) (hj : j < 4) :
    encCore v ⟨4 * i + j, by omega⟩ =
      (encodeGroup (v ⟨3 * i, by omega⟩) (v ⟨3 * i + 1, by omega⟩) (v ⟨3 * i + 2, by omega⟩)).getD j 0 := by
  rw [encCore_lane, encSx_lane]
  have e1 : (4 * i + j) / 4 = i := by omega
  have e2 : (4 * i + j) % 4 = j := by omega
  simp only [sexByte, e1, e2]
  generalize v ⟨3 * i, by omega⟩ = x
  generalize v ⟨3 * i + 1, by omega⟩ = y
  generalize v ⟨3 * i + 2, by omega⟩ = z
  obtain _ | _ | _ | _ | j := j
  · rw [encMapB_enc6]; simp [encodeGroup, sextets, group]
  · rw [encMapB_enc6]; simp [encodeGroup, sextets, group]
  · rw [encMapB_enc6]; simp [encodeGroup, sextets, group]
  · rw [encMapB_enc6]; simp [encodeGroup, sextets, group]
  · omega

theorem encCore_encode (s : State) (off : Nat) :
    List.ofFn (encCore (loadV s rsi off)) = VB64.encode (s.mem.read (s.r rsi + BitVec.ofNat 64 off) 12) := by
  apply eq_encode_of _ _ 4 (by simp) (by simp)
  intro i hi j hj hp
  simp only [List.getElem_ofFn]
  rw [show (⟨4 * i + j, by simpa using hp⟩ : Fin 16) = ⟨4 * i + j, by omega⟩ from rfl, encCore_grp _ i j hi hj]
  simp only [grp, Mem.read_getD _ _ 12 _ (by omega : 3 * i < 12),
    Mem.read_getD _ _ 12 _ (by omega : 3 * i + 1 < 12), Mem.read_getD _ _ 12 _ (by omega : 3 * i + 2 < 12)]
  rfl

theorem encRegs_of {s s' : State} (h : ∀ k : X, 7 ≤ k.val → s'.x k = s.x k) (hR : EncRegs s) : EncRegs s' :=
  { c7 := by rw [h 7 (by decide), hR.c7]
    c8 := by rw [h 8 (by decide), hR.c8]
    c9 := by rw [h 9 (by decide), hR.c9]
    c10 := by rw [h 10 (by decide), hR.c10]
    c11 := by rw [h 11 (by decide), hR.c11]
    c12 := by rw [h 12 (by decide), hR.c12]
    c13 := by rw [h 13 (by decide), hR.c13]
    c14 := by rw [h 14 (by decide), hR.c14]
    c15 := by rw [h 15 (by decide), hR.c15] }

theorem xk_not_mem (k : X) (hk : 7 ≤ k.val) (a b c : X) (ha : a.val < 7) (hb : b.val < 7) (hc : c.val < 7) :
    k ∉ [a, b, c] := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
  refine ⟨?_, ?_, ?_⟩ <;> intro e <;> subst e <;> omega

/-- The two 16-char SSE stores; the second load must not see the first store. -/
theorem sse_step (s : State) (hR : EncRegs s)
    (hsrc : (s.r rsi).toNat + 24 < 2 ^ 64) (hdst : (s.r rdi).toNat + 32 < 2 ^ 64)
    (hd : (s.r rdi).toNat + 16 ≤ (s.r rsi).toNat + 12 ∨ (s.r rsi).toNat + 24 ≤ (s.r rdi).toNat) :
    EncStep 24 s (isa.runBlock encSseBody s) := by
  rw [encSseBody, Isa.runBlock_append, Isa.runBlock_append]
  have m0 := encSse_mem s hR 0 0 1 2 (Or.inl rfl)
  have r0 := encSse_r s 0 0 1 2
  have x0 := encSse_x s 0 0 1 2
  rw [encCore_encode] at m0
  generalize isa.runBlock (encSse 0 0 1 2) s = s1 at m0 r0 x0
  have hR1 : EncRegs s1 := encRegs_of (fun k hk => x0 k (xk_not_mem k hk _ _ _ (by decide) (by decide) (by decide))) hR
  have m1 := encSse_mem s1 hR1 12 3 4 5 (Or.inr rfl)
  have r1 := encSse_r s1 12 3 4 5
  have x1 := encSse_x s1 12 3 4 5
  rw [encCore_encode] at m1
  generalize isa.runBlock (encSse 12 3 4 5) s1 = s2 at m1 r1 x1
  have hl0 : (VB64.encode (s.mem.read (s.r rsi + BitVec.ofNat 64 0) 12)).length = 16 := by
    rw [encode_length]; simp
  have rd : s1.mem.read (s.r rsi + BitVec.ofNat 64 12) 12 = s.mem.read (s.r rsi + BitVec.ofNat 64 12) 12 := by
    rw [m0, Mem.read_write_disjoint]
    · rw [toNat_add_of_lt (by omega)]; omega
    · rw [add_ofNat_zero, hl0]; omega
    · rw [add_ofNat_zero, hl0, toNat_add_of_lt (by omega)]; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem_block (is := [addi rsi 24, addi rdi 32, subi rdx 24]) (by decide), m1, r0 rdi, r0 rsi, rd, m0]
    rw [show (0 / 3 * 4 : Nat) = 0 from rfl, show (12 / 3 * 4 : Nat) = 16 from rfl, add_ofNat_zero,
      add_ofNat_zero, show (16 : Nat) = (VB64.encode (s.mem.read (s.r rsi) 12)).length by
        rw [encode_length]; simp, Mem.write_append _ _ _ _ (by simp [encode_length]),
      ← encode_append _ _ (by simp), Mem.read_take _ _ 24 12 (by omega), Mem.read_sub _ _ 24 12 12 (by omega),
      ← List.take_add, List.take_of_length_le (by simp)]
  · rsimp; simp [rdi, rsi, rdx, r1, r0]
  · rsimp; simp [rdi, rsi, rdx, r1, r0]
  · rsimp; simp [rdi, rsi, rdx, r1, r0]
  · rsimp; simp [rdi, rsi, rdx, r8, r1, r0]
  · intro k hk
    rw [x_block_all (is := [addi rsi 24, addi rdi 32, subi rdx 24]) (by decide),
      x1 k (xk_not_mem k hk _ _ _ (by decide) (by decide) (by decide)),
      x0 k (xk_not_mem k hk _ _ _ (by decide) (by decide) (by decide))]

end VB64.X86
