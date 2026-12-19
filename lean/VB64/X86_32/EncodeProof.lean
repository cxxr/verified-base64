import VB64.X86_32.Frame

/-! # i686 encode: block lemmas -/

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace VB64.X86_32
open Instr

variable [A : Alphabet]

/-! ## Scalar: one sextet -/

/-- What `encMap` computes from a sextet in ecx. -/
def encX (w : BitVec 32) : BitVec 32 :=
  w + (((25 - w).sshiftRight 31 &&& 6) - ((51 - w).sshiftRight 31 &&& 75) -
    ((61 - w).sshiftRight 31 &&& BitVec.ofNat 32 (58 - char62)) +
    ((62 - w).sshiftRight 31 &&& BitVec.ofNat 32 (char63 - char62 - 1))) + 65

theorem enc6_eq_encX : ∀ v : BitVec 6, enc6 v = (encX (v.setWidth 32)).extractLsb' 0 8 := by decide_alphabet

theorem encMap_rcx (s : State) : (isa.runBlock encMap s).r ecx = encX (s.r ecx) := by
  simp only [encMap]; rsimp; simp only [ecx, ebx, edx]
  simp [encX]

def sextetPre (k : Nat) : List Instr := [ mov ecx eax, shri ecx (18 - 6 * k), andi ecx 63 ] ++ encMap

theorem encSextet_split (k : Nat) : encSextet k = sextetPre k ++ [stb edi k ecx] := by
  simp [encSextet, sextetPre]

theorem sextetPre_rcx (s : State) (k : Nat) :
    (isa.runBlock (sextetPre k) s).r ecx = encX ((s.r eax >>> (18 - 6 * k)) &&& 63) := by
  rw [sextetPre, Isa.runBlock_append, encMap_rcx]
  congr 1

theorem encSextet_r (s : State) (k : Nat) (r : Reg) (hr : r ∉ [ecx, ebx, edx]) :
    (isa.runBlock (encSextet k) s).r r = s.r r :=
  r_block _ (by simp [encSextet, encMap, rIn, writesR, ecx, ebx, edx]) s r hr

theorem encSextet_x (s : State) (k : Nat) : (isa.runBlock (encSextet k) s).x = s.x :=
  x_block_all (by simp [encSextet, encMap, xIn, writesX]) s

theorem encSextet_mem (s : State) (k : Nat) :
    (isa.runBlock (encSextet k) s).mem =
      s.mem.write (s.r edi + BitVec.ofNat 32 k) [enc6 ((s.r eax >>> (18 - 6 * k)).setWidth 6)] := by
  rw [encSextet_split, Isa.runBlock_append]
  have h := sextetPre_rcx s k
  have hm := mem_block (is := sextetPre k) (by simp [sextetPre, encMap, noStore]) s
  have h7 := r_block [ecx, ebx, edx] (is := sextetPre k)
    (by simp [sextetPre, encMap, rIn, writesR, ecx, ebx, edx]) s edi (by decide)
  generalize isa.runBlock (sextetPre k) s = s1 at h hm h7
  rsimp; simp only [hm, h7, h, leBytes_one]
  rw [enc6_eq_encX]
  congr 4
  generalize s.r eax >>> (18 - 6 * k) = x
  bv_decide

/-- Four sextets of eax stored at edi. -/
def sextets4 : List Instr := encSextet 0 ++ encSextet 1 ++ encSextet 2 ++ encSextet 3

theorem sextets4_r (s : State) (r : Reg) (hr : r ∉ [ecx, ebx, edx]) :
    (isa.runBlock sextets4 s).r r = s.r r := by
  rw [sextets4, Isa.runBlock_append, Isa.runBlock_append, Isa.runBlock_append, encSextet_r _ _ r hr,
    encSextet_r _ _ r hr, encSextet_r _ _ r hr, encSextet_r _ _ r hr]

theorem sextets4_x (s : State) : (isa.runBlock sextets4 s).x = s.x := by
  rw [sextets4, Isa.runBlock_append, Isa.runBlock_append, Isa.runBlock_append, encSextet_x, encSextet_x,
    encSextet_x, encSextet_x]

theorem sextets4_mem (s : State) :
    (isa.runBlock sextets4 s).mem = s.mem.write (s.r edi)
      [enc6 ((s.r eax >>> 18).setWidth 6), enc6 ((s.r eax >>> 12).setWidth 6),
       enc6 ((s.r eax >>> 6).setWidth 6), enc6 ((s.r eax).setWidth 6)] := by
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
  have a1 : s1.r eax = s.r eax := r0 _ (by decide)
  have d1 : s1.r edi = s.r edi := r0 _ (by decide)
  have a2 : s2.r eax = s.r eax := by rw [r1 _ (by decide), a1]
  have d2 : s2.r edi = s.r edi := by rw [r1 _ (by decide), d1]
  have a3 : s3.r eax = s.r eax := by rw [r2 _ (by decide), a2]
  have d3 : s3.r edi = s.r edi := by rw [r2 _ (by decide), d2]
  rw [m3, a3, d3, m2, a2, d2, m1, a1, d1, m0, add_ofNat_zero, write4]
  simp

/-! ## Scalar blocks -/

abbrev ib (s : State) (k : Nat) : Byte := s.mem (s.r esi + BitVec.ofNat 32 k)

/-- What every encode block does, in terms of a chunk of `c` input bytes. -/
structure EncStep (c : Nat) (s s' : State) : Prop where
  mem : s'.mem = s.mem.write (s.r edi) (VB64.encode (s.mem.read (s.r esi) c))
  edi : s'.r edi = s.r edi + BitVec.ofNat 32 ((c + 2) / 3 * 4)
  esi : s'.r esi = s.r esi + BitVec.ofNat 32 c
  ebp : s'.r ebp = s.r ebp - BitVec.ofNat 32 c
  sp : s'.r esp = s.r esp
  xk : ∀ k : X, 4 ≤ k.val → s'.x k = s.x k

/-- The tails write one final group and leave esi, ebp alone. -/
structure TailStep (pad : Bool) (c : Nat) (s s' : State) : Prop where
  mem : s'.mem = s.mem.write (s.r edi) (enc pad (s.mem.read (s.r esi) c))
  edi : s'.r edi = s.r edi + BitVec.ofNat 32 (encCap pad c)
  sp : s'.r esp = s.r esp
  xk : ∀ k : X, 4 ≤ k.val → s'.x k = s.x k

def load3 : List Instr :=
  [ ldb eax esi 0, shli eax 16, ldb ecx esi 1, shli ecx 8, or eax ecx, ldb ecx esi 2, or eax ecx ]
def load2 : List Instr := [ ldb eax esi 0, shli eax 16, ldb ecx esi 1, shli ecx 8, or eax ecx ]
def load1 : List Instr := [ ldb eax esi 0, shli eax 16 ]

theorem load3_rax (s : State) : (isa.runBlock load3 s).r eax =
    ((ib s 0).zeroExtend 32 <<< 16) ||| ((ib s 1).zeroExtend 32 <<< 8) ||| (ib s 2).zeroExtend 32 := by
  simp only [load3]; rsimp; simp [eax, ecx, esi, ib]
theorem load2_rax (s : State) : (isa.runBlock load2 s).r eax =
    ((ib s 0).zeroExtend 32 <<< 16) ||| ((ib s 1).zeroExtend 32 <<< 8) := by
  simp only [load2]; rsimp; simp [eax, ecx, esi, ib]
theorem load1_rax (s : State) : (isa.runBlock load1 s).r eax = (ib s 0).zeroExtend 32 <<< 16 := by
  simp only [load1]; rsimp; simp [eax, ecx, esi, ib]

theorem Mem.read3 (m : Mem) (a : BitVec 32) :
    m.read a 3 = [m (a + BitVec.ofNat 32 0), m (a + BitVec.ofNat 32 1), m (a + BitVec.ofNat 32 2)] := by
  simp [Mem.read, List.ofFn_succ]
theorem Mem.read2 (m : Mem) (a : BitVec 32) :
    m.read a 2 = [m (a + BitVec.ofNat 32 0), m (a + BitVec.ofNat 32 1)] := by
  simp [Mem.read, List.ofFn_succ]
theorem Mem.read1 (m : Mem) (a : BitVec 32) : m.read a 1 = [m (a + BitVec.ofNat 32 0)] := by
  simp [Mem.read, List.ofFn_succ]

theorem padChar_eq : padChar = 61 := by decide

theorem encScalarBody_eq : encScalarBody = load3 ++ sextets4 ++ [addi edi 4, addi esi 3, subi ebp 3] := by
  simp [encScalarBody, load3, sextets4]

macro "frame_tac" : tactic => `(tactic| first
  | decide
  | simp [rIn, xIn, writesR, writesX, noStore, load3, load2, load1, eax, ecx, ebp, esi, edi, esp, ebx, edx])

theorem group3 (a b c : Byte) :
    let w := (a.zeroExtend 32 <<< 16) ||| (b.zeroExtend 32 <<< 8) ||| c.zeroExtend 32
    [enc6 ((w >>> 18).setWidth 6), enc6 ((w >>> 12).setWidth 6), enc6 ((w >>> 6).setWidth 6),
      enc6 (w.setWidth 6)] = VB64.encode [a, b, c] := by
  simp only [VB64.encode, encodeGroup, sextets, group, List.append_nil, List.cons.injEq, and_true]
  exact ⟨congrArg enc6 (by bv_decide), congrArg enc6 (by bv_decide), congrArg enc6 (by bv_decide),
    congrArg enc6 (by bv_decide)⟩

theorem group2 (a b : Byte) :
    [enc6 ((((a.zeroExtend 32 <<< 16) ||| (b.zeroExtend 32 <<< 8)) >>> 18).setWidth 6),
     enc6 ((((a.zeroExtend 32 <<< 16) ||| (b.zeroExtend 32 <<< 8)) >>> 12).setWidth 6),
     enc6 ((((a.zeroExtend 32 <<< 16) ||| (b.zeroExtend 32 <<< 8)) >>> 6).setWidth 6),
      61] = VB64.encode [a, b] := by
  simp only [VB64.encode, encodeGroup, sextets, group, padChar_eq, List.take_succ_cons, List.take_zero,
    List.cons_append, List.nil_append, List.cons.injEq, and_true]
  exact ⟨congrArg enc6 (by bv_decide), congrArg enc6 (by bv_decide), congrArg enc6 (by bv_decide)⟩

theorem group1 (a : Byte) :
    [enc6 ((a.zeroExtend 32 <<< 16 >>> 18).setWidth 6), enc6 ((a.zeroExtend 32 <<< 16 >>> 12).setWidth 6),
      61, 61] = VB64.encode [a] := by
  simp only [VB64.encode, encodeGroup, sextets, group, padChar_eq, List.take_succ_cons, List.take_zero,
    List.cons_append, List.nil_append, List.cons.injEq, and_true]
  exact ⟨congrArg enc6 (by bv_decide), congrArg enc6 (by bv_decide)⟩

theorem leBytes_61 : leBytes (61 : BitVec 32) 1 = [61] := by decide

theorem scalar_step (s : State) : EncStep 3 s (isa.runBlock encScalarBody s) := by
  rw [encScalarBody_eq, Isa.runBlock_append, Isa.runBlock_append]
  have l0 := load3_rax s
  have lm := mem_block (is := load3) (by frame_tac) s
  have lr := fun r hr => r_block [eax, ecx] (is := load3) (by frame_tac) s r hr
  have lx := x_block_all (is := load3) (by frame_tac) s
  generalize isa.runBlock load3 s = s1 at l0 lm lr lx
  have m := sextets4_mem s1
  have rr := fun r hr => sextets4_r s1 r hr
  have xx := sextets4_x s1
  generalize isa.runBlock sextets4 s1 = s2 at m rr xx
  have e7 : s2.r 7 = s.r 7 := by rw [rr _ (by decide), lr _ (by decide)]
  have e6 : s2.r 6 = s.r 6 := by rw [rr _ (by decide), lr _ (by decide)]
  have e2 : s2.r 5 = s.r 5 := by rw [rr _ (by decide), lr _ (by decide)]
  have e8 : s2.r 4 = s.r 4 := by rw [rr _ (by decide), lr _ (by decide)]
  have d1 : s1.r edi = s.r edi := lr _ (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rsimp
    rw [m, d1, lm, l0, Mem.read3, group3]
  · rsimp; simp [edi, esi, ebp, e7]
  · rsimp; simp [edi, esi, ebp, e6]
  · rsimp; simp [edi, esi, ebp, e2]
  · rsimp; simp [edi, esi, ebp, esp, e8]
  · intro k hk; rsimp; simp [xx, lx]

def tail1Fin : List Instr := [movi ecx 61, stb edi 2 ecx, stb edi 3 ecx, addi edi 4]
def tail2Fin : List Instr := [movi ecx 61, stb edi 3 ecx, addi edi 4]

theorem tail1Fin_mem (t : State) : (isa.runBlock tail1Fin t).mem =
    (t.mem.write (t.r edi + BitVec.ofNat 32 2) [61]).write (t.r edi + BitVec.ofNat 32 3) [61] := by
  simp only [tail1Fin]; rsimp; simp [edi, ecx, leBytes_one]
theorem tail1Fin_rdi (t : State) : (isa.runBlock tail1Fin t).r edi = t.r edi + BitVec.ofNat 32 4 := by
  simp only [tail1Fin]; rsimp; simp [edi, ecx]
theorem tail2Fin_mem (t : State) : (isa.runBlock tail2Fin t).mem =
    t.mem.write (t.r edi + BitVec.ofNat 32 3) [61] := by
  simp only [tail2Fin]; rsimp; simp [edi, ecx, leBytes_one]
theorem tail2Fin_rdi (t : State) : (isa.runBlock tail2Fin t).r edi = t.r edi + BitVec.ofNat 32 4 := by
  simp only [tail2Fin]; rsimp; simp [edi, ecx]

def sextets2 : List Instr := encSextet 0 ++ encSextet 1
def sextets3 : List Instr := encSextet 0 ++ encSextet 1 ++ encSextet 2

theorem sextets2_r (s : State) (r : Reg) (hr : r ∉ [ecx, ebx, edx]) :
    (isa.runBlock sextets2 s).r r = s.r r := by
  rw [sextets2, Isa.runBlock_append, encSextet_r _ _ r hr, encSextet_r _ _ r hr]

theorem sextets2_x (s : State) : (isa.runBlock sextets2 s).x = s.x := by
  rw [sextets2, Isa.runBlock_append, encSextet_x, encSextet_x]

theorem sextets2_mem (s : State) :
    (isa.runBlock sextets2 s).mem = s.mem.write (s.r edi)
      [enc6 ((s.r eax >>> 18).setWidth 6), enc6 ((s.r eax >>> 12).setWidth 6)] := by
  rw [sextets2, Isa.runBlock_append]
  have r0 := fun r hr => encSextet_r s 0 r hr
  have m0 := encSextet_mem s 0
  generalize isa.runBlock (encSextet 0) s = s1 at r0 m0
  have m1 := encSextet_mem s1 1
  have a1 : s1.r eax = s.r eax := r0 _ (by decide)
  have d1 : s1.r edi = s.r edi := r0 _ (by decide)
  rw [m1, a1, d1, m0, add_ofNat_zero, write2]

theorem sextets3_r (s : State) (r : Reg) (hr : r ∉ [ecx, ebx, edx]) :
    (isa.runBlock sextets3 s).r r = s.r r := by
  rw [sextets3, Isa.runBlock_append, Isa.runBlock_append, encSextet_r _ _ r hr,
    encSextet_r _ _ r hr, encSextet_r _ _ r hr]

theorem sextets3_x (s : State) : (isa.runBlock sextets3 s).x = s.x := by
  rw [sextets3, Isa.runBlock_append, Isa.runBlock_append, encSextet_x, encSextet_x, encSextet_x]

theorem sextets3_mem (s : State) :
    (isa.runBlock sextets3 s).mem = s.mem.write (s.r edi)
      [enc6 ((s.r eax >>> 18).setWidth 6), enc6 ((s.r eax >>> 12).setWidth 6),
       enc6 ((s.r eax >>> 6).setWidth 6)] := by
  rw [sextets3, Isa.runBlock_append, Isa.runBlock_append]
  have r0 := fun r hr => encSextet_r s 0 r hr
  have m0 := encSextet_mem s 0
  generalize isa.runBlock (encSextet 0) s = s1 at r0 m0
  have r1 := fun r hr => encSextet_r s1 1 r hr
  have m1 := encSextet_mem s1 1
  generalize isa.runBlock (encSextet 1) s1 = s2 at r1 m1
  have m2 := encSextet_mem s2 2
  have a1 : s1.r eax = s.r eax := r0 _ (by decide)
  have d1 : s1.r edi = s.r edi := r0 _ (by decide)
  have a2 : s2.r eax = s.r eax := by rw [r1 _ (by decide), a1]
  have d2 : s2.r edi = s.r edi := by rw [r1 _ (by decide), d1]
  rw [m2, a2, d2, m1, a1, d1, m0, add_ofNat_zero, write3]

theorem encTail1_eq : encTail1 = load1 ++ sextets2 ++ tail1Fin := by
  simp [encTail1, load1, sextets2, tail1Fin]
theorem encTail2_eq : encTail2 = load2 ++ sextets3 ++ tail2Fin := by
  simp [encTail2, load2, sextets3, tail2Fin]

theorem tail1_step (s : State) : TailStep true 1 s (isa.runBlock encTail1 s) := by
  rw [encTail1_eq, Isa.runBlock_append, Isa.runBlock_append]
  have l0 := load1_rax s
  have lm := mem_block (is := load1) (by frame_tac) s
  have lr := fun r hr => r_block [eax, ecx] (is := load1) (by frame_tac) s r hr
  have lx := x_block_all (is := load1) (by frame_tac) s
  generalize isa.runBlock load1 s = s1 at l0 lm lr lx
  have m := sextets2_mem s1
  have rr := fun r hr => sextets2_r s1 r hr
  have xx := sextets2_x s1
  generalize isa.runBlock sextets2 s1 = s2 at m rr xx
  have e7 : s2.r edi = s.r edi := by rw [rr _ (by decide), lr _ (by decide)]
  have e8 : s2.r esp = s.r esp := by rw [rr _ (by decide), lr _ (by decide)]
  have d1 : s1.r edi = s.r edi := lr _ (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · show _ = s.mem.write (s.r edi) (VB64.encode _)
    rw [tail1Fin_mem, e7, m, d1, lm, l0, Mem.read1, write_snoc _ _ _ _ 2 rfl (by simp),
      write_snoc _ _ _ _ 3 rfl (by simp), add_ofNat_zero, ← group1]
    simp only [ib, add_ofNat_zero, List.cons_append, List.nil_append]
  · rw [tail1Fin_rdi, e7]; rfl
  · rw [r_block [ecx, edi] (is := tail1Fin) (by decide) _ _ (by decide), e8]
  · intro k hk; rw [x_block_all (is := tail1Fin) (by decide), xx, lx]

theorem tail2_step (s : State) : TailStep true 2 s (isa.runBlock encTail2 s) := by
  rw [encTail2_eq, Isa.runBlock_append, Isa.runBlock_append]
  have l0 := load2_rax s
  have lm := mem_block (is := load2) (by frame_tac) s
  have lr := fun r hr => r_block [eax, ecx] (is := load2) (by frame_tac) s r hr
  have lx := x_block_all (is := load2) (by frame_tac) s
  generalize isa.runBlock load2 s = s1 at l0 lm lr lx
  have m := sextets3_mem s1
  have rr := fun r hr => sextets3_r s1 r hr
  have xx := sextets3_x s1
  generalize isa.runBlock sextets3 s1 = s2 at m rr xx
  have e7 : s2.r edi = s.r edi := by rw [rr _ (by decide), lr _ (by decide)]
  have e8 : s2.r esp = s.r esp := by rw [rr _ (by decide), lr _ (by decide)]
  have d1 : s1.r edi = s.r edi := lr _ (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · show _ = s.mem.write (s.r edi) (VB64.encode _)
    rw [tail2Fin_mem, e7, m, d1, lm, l0, Mem.read2, write_snoc _ _ _ _ 3 rfl (by simp),
      add_ofNat_zero, ← group2]
    simp only [ib, add_ofNat_zero, List.cons_append, List.nil_append]
  · rw [tail2Fin_rdi, e7]; rfl
  · rw [r_block [ecx, edi] (is := tail2Fin) (by decide) _ _ (by decide), e8]
  · intro k hk; rw [x_block_all (is := tail2Fin) (by decide), xx, lx]

/-! ### Without padding -/

theorem encTail1Raw_eq : encTail1Raw = load1 ++ sextets2 ++ [addi edi 2] := by
  simp [encTail1Raw, load1, sextets2]
theorem encTail2Raw_eq : encTail2Raw = load2 ++ sextets3 ++ [addi edi 3] := by
  simp [encTail2Raw, load2, sextets3]

theorem addi_edi (k : Nat) (t : State) : (isa.runBlock [addi edi k] t).r edi = t.r edi + BitVec.ofNat 32 k := by
  rsimp; simp [edi]

theorem raw2 (a b : Byte) :
    [enc6 ((((a.zeroExtend 32 <<< 16) ||| (b.zeroExtend 32 <<< 8)) >>> 18).setWidth 6),
     enc6 ((((a.zeroExtend 32 <<< 16) ||| (b.zeroExtend 32 <<< 8)) >>> 12).setWidth 6),
     enc6 ((((a.zeroExtend 32 <<< 16) ||| (b.zeroExtend 32 <<< 8)) >>> 6).setWidth 6)] =
      VB64.encodeRaw [a, b] := by
  have := group2 a b
  simp only [VB64.encode, encodeGroup, List.take_succ_cons, List.take_zero, List.cons_append, List.nil_append,
    List.cons.injEq] at this
  simp only [VB64.encodeRaw, encodeGroup, List.take_succ_cons, List.take_zero, List.cons.injEq, and_true]
  exact ⟨this.1, this.2.1, this.2.2.1⟩

theorem raw1 (a : Byte) :
    [enc6 ((a.zeroExtend 32 <<< 16 >>> 18).setWidth 6), enc6 ((a.zeroExtend 32 <<< 16 >>> 12).setWidth 6)] =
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
  have lr := fun r hr => r_block [eax, ecx] (is := load1) (by frame_tac) s r hr
  have lx := x_block_all (is := load1) (by frame_tac) s
  generalize isa.runBlock load1 s = s1 at l0 lm lr lx
  have m := sextets2_mem s1
  have rr := fun r hr => sextets2_r s1 r hr
  have xx := sextets2_x s1
  generalize isa.runBlock sextets2 s1 = s2 at m rr xx
  have e7 : s2.r edi = s.r edi := by rw [rr _ (by decide), lr _ (by decide)]
  have e8 : s2.r esp = s.r esp := by rw [rr _ (by decide), lr _ (by decide)]
  have d1 : s1.r edi = s.r edi := lr _ (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · show _ = s.mem.write (s.r edi) (VB64.encodeRaw _)
    rw [mem_block (is := [addi edi 2]) (by decide), m, d1, lm, l0, Mem.read1, ← raw1]
  · rw [addi_edi, e7]; rfl
  · rw [r_block [edi] (is := [addi edi 2]) (by decide) _ _ (by decide), e8]
  · intro k hk; rw [x_block_all (is := [addi edi 2]) (by decide), xx, lx]

theorem raw2_step (s : State) : TailStep false 2 s (isa.runBlock encTail2Raw s) := by
  rw [encTail2Raw_eq, Isa.runBlock_append, Isa.runBlock_append]
  have l0 := load2_rax s
  have lm := mem_block (is := load2) (by frame_tac) s
  have lr := fun r hr => r_block [eax, ecx] (is := load2) (by frame_tac) s r hr
  have lx := x_block_all (is := load2) (by frame_tac) s
  generalize isa.runBlock load2 s = s1 at l0 lm lr lx
  have m := sextets3_mem s1
  have rr := fun r hr => sextets3_r s1 r hr
  have xx := sextets3_x s1
  generalize isa.runBlock sextets3 s1 = s2 at m rr xx
  have e7 : s2.r edi = s.r edi := by rw [rr _ (by decide), lr _ (by decide)]
  have e8 : s2.r esp = s.r esp := by rw [rr _ (by decide), lr _ (by decide)]
  have d1 : s1.r edi = s.r edi := lr _ (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · show _ = s.mem.write (s.r edi) (VB64.encodeRaw _)
    rw [mem_block (is := [addi edi 3]) (by decide), m, d1, lm, l0, Mem.read2, ← raw2]
  · rw [addi_edi, e7]; rfl
  · rw [r_block [edi] (is := [addi edi 3]) (by decide) _ _ (by decide), e8]
  · intro k hk; rw [x_block_all (is := [addi edi 3]) (by decide), xx, lx]

theorem tail_step (pad : Bool) (r : Nat) (hr : r = 1 ∨ r = 2) (s : State) :
    TailStep pad r s (isa.runBlock (encTail pad r) s) := by
  rcases hr with rfl | rfl <;> cases pad
  · exact raw1_step s
  · exact tail1_step s
  · exact raw2_step s
  · exact tail2_step s

end VB64.X86_32
