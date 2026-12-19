import VB64.Wasm.DecodeProof

/-! # WebAssembly decode: the final group and the whole functions -/

set_option linter.all false

namespace VB64.Wasm
open Instr
open Arm32 (toNat_add_of_lt32 ofNat_add_ofNat32 ofNat_sub_ofNat32)
open Arm32.Mem32 (read_length read_getD read_write_disjoint read_sub write_append write_nil)

variable [A : Alphabet]

/-! ## The final group -/

/-- What the code after the loops does with chars that decode to `dl`. It
    writes `len` bytes, of which the last `r8 + r9` do not count. -/
structure Tail (dl : Option (List Byte)) (len : Nat) (s s' : State) : Prop where
  mem : ∃ B : List Byte, B.length = len ∧ s'.mem = s.mem.write (s.r 0) B ∧
    ∀ out, dl = some out → out <+: B ∧ BitVec.ofNat 32 len - s'.r 8 - s'.r 9 = BitVec.ofNat 32 out.length
  err : errOf s' ↔ errOf s ∨ dl = none
  r0 : s'.r 0 = s.r 0 + BitVec.ofNat 32 len
  r3 : s'.r 3 = s.r 3

theorem no_tail (s : State) (h8 : s.r 8 = 0) (h9 : s.r 9 = 0) : Tail (some []) 0 s (isa.runBlock [] s) where
  mem := ⟨[], rfl, by simp [Isa.runBlock, write_nil], by
    rintro out h; cases h; exact ⟨List.prefix_refl _, by simp [Isa.runBlock, h8, h9]⟩⟩
  err := by simp [Isa.runBlock]
  r0 := by simp [Isa.runBlock]
  r3 := rfl

theorem bad_tail (s : State) : Tail none 0 s (isa.runBlock decBad s) where
  mem := ⟨[], rfl, by simp only [decBad]; run; rw [write_nil], by rintro out h; cases h⟩
  err := by
    simp only [or_true, iff_true]
    left; simp only [decBad]; run
  r0 := by simp only [decBad]; run; simp
  r3 := by simp only [decBad]; run

theorem fill2 (a b : Byte) :
    (a.setWidth 32 ||| b.setWidth 32 <<< 8 ||| 0x41410000 : BitVec 32) = (65 : Byte) ++ (65 : Byte) ++ b ++ a := by
  bv_decide
theorem fill3 (a b c : Byte) :
    (a.setWidth 32 ||| b.setWidth 32 <<< 8 ||| c.setWidth 32 <<< 16 ||| 0x41000000 : BitVec 32) =
      (65 : Byte) ++ c ++ b ++ a := by bv_decide

theorem byte_zero (x : BitVec 32) (k : Nat) (hk : k = 1 ∨ k = 2) :
    (x >>> (8 * k) &&& 0xff = 0) ↔ byte x k = 0 := by
  rcases hk with rfl | rfl <;> simp only [byte] <;> constructor <;> intro h <;> bv_decide

/-- Bytes 1 and 2 of a quad with a zero sextet at the end. -/
theorem quad_zero (q0 q1 q2 : BitVec 6) :
    ((bytesOf (q0 ++ q1 ++ q2 ++ (0 : BitVec 6))).getD 2 0 = 0 ↔ q2.extractLsb' 0 2 = 0) ∧
    ((bytesOf (q0 ++ q1 ++ (0 : BitVec 6) ++ (0 : BitVec 6))).getD 1 0 = 0 ↔ q1.extractLsb' 0 4 = 0) := by
  simp only [bytesOf, List.getD_cons_succ, List.getD_cons_zero]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> intro h <;> bv_decide

theorem quadBytes_A2 (c0 c1 : Byte) : quadBytes c0 c1 65 65 = quadBytes c0 c1 padChar padChar := by
  simp only [quadBytes, qval_A, qval_pad]
theorem quadBytes_A1 (c0 c1 c2 : Byte) : quadBytes c0 c1 c2 65 = quadBytes c0 c1 c2 padChar := by
  simp only [quadBytes, qval_A, qval_pad]

theorem getD3 {a b c : Byte} {l : List Byte} (h : [a, b, c] = l) :
    a = l.getD 0 0 ∧ b = l.getD 1 0 ∧ c = l.getD 2 0 := by subst h; exact ⟨rfl, rfl, rfl⟩

/-- `twoOk`: two leftover chars are valid. It is the condition in `decodeRaw_two_eq`. -/
abbrev twoOk (c0 c1 : Byte) : Bool := qok c0 && qok c1 && decide ((qval c1).extractLsb' 0 4 = 0)
abbrev threeOk (c0 c1 c2 : Byte) : Bool :=
  qok c0 && qok c1 && qok c2 && decide ((qval c2).extractLsb' 0 2 = 0)

theorem not_or_zero {E Q : Prop} {x : Prop} {b : Bool} (h : Q ∧ x ↔ b = true) :
    ((E ∨ ¬Q) ∨ (¬x)) ↔ (E ∨ b = false) := by
  rw [← Bool.not_eq_true, ← h]
  rcases Classical.em Q with q | q <;> rcases Classical.em x with y | y <;> simp [q, y]

theorem errOf_r7 {s t : State} {x : BitVec 32} (h7 : t.r 7 = s.r 7 ||| x) (hv : t.v 5 = s.v 5) :
    errOf t ↔ errOf s ∨ x ≠ 0 := by
  unfold errOf
  rw [h7, hv]
  have : (s.r 7 ||| x = 0) ↔ s.r 7 = 0 ∧ x = 0 := by
    constructor
    · intro h; constructor <;> bv_decide
    · rintro ⟨a, b⟩; rw [a, b]; rfl
  simp only [ne_eq, this]
  generalize (∃ i, ¬s.v 5 i = 0) = E
  by_cases a : s.r 7 = 0#32 <;> by_cases b : x = 0#32 <;> by_cases c : E <;> simp [a, b, c]

def twoLoad : List Instr := [ ldb 4 1 0, ldb 5 1 1, shli 5 5 8, or 4 4 5, ori 4 4 0x41410000 ]
def twoFin : List Instr := [ shri 5 4 8, andi 5 5 0xff, or 7 7 5, stb 0 0 4, addi 0 0 1 ]
def threeLoad : List Instr :=
  [ ldb 4 1 0, ldb 5 1 1, shli 5 5 8, or 4 4 5, ldb 5 1 2, shli 5 5 16, or 4 4 5, ori 4 4 0x41000000 ]
def threeFin : List Instr := [ shri 5 4 16, andi 5 5 0xff, or 7 7 5, st16 0 0 4, addi 0 0 2 ]
theorem decTwo_split : decTwo = twoLoad ++ decQuad ++ twoFin := rfl
theorem decThree_split : decThree = threeLoad ++ decQuad ++ threeFin := rfl

/-- A scalar load block, then `decQuad`. -/
theorem load_quad (ld : List Instr) (hr : ld.all (rIn [4, 5, 6, 8, 9, 10]) = true) (hv : ld.all (vIn []) = true)
    (hm : ld.all noStore = true) (s : State) (hR : DecRegs s) (a b c d : Byte)
    (h4 : (isa.runBlock ld s).r 4 = d ++ c ++ b ++ a) :
    let t := isa.runBlock decQuad (isa.runBlock ld s)
    let q := [a, b, c, d].all qok = true
    (errOf t ↔ errOf s ∨ ¬q) ∧
    (q → [byte (t.r 4) 0, byte (t.r 4) 1, byte (t.r 4) 2] = quadBytes a b c d) ∧
    t.mem = s.mem ∧ (∀ r : Reg, r ∉ [4, 5, 6, 8, 9, 10] → t.r r = s.r r) ∧
    (∀ r : Reg, r ≠ 4 → t.r r = (isa.runBlock ld s).r r) := by
  intro t q
  have lr := fun r hr' => r_block _ hr s r hr'
  have lv : (isa.runBlock ld s).v = s.v := by funext r; exact v_block [] hv s r (by simp)
  have lm := mem_block hm s
  obtain ⟨qe, qb, qm, qr, -⟩ := quad_spec (isa.runBlock ld s) (decRegs_of (fun k _ => congrFun lv k) hR)
  obtain ⟨b0, b1, b2, b3⟩ := w32_bytes a b c d
  rw [h4, quadOk_iff] at qe qb
  rw [b0, b1, b2, b3] at qb
  refine ⟨?_, qb, by rw [qm, lm], fun r hr' => ?_, qr⟩
  · rw [qe]; unfold errOf; rw [lr 7 (by decide), lv]
  · rw [qr r (by rintro rfl; simp at hr'), lr r hr']

theorem two_tail (s : State) (hR : DecRegs s) (h8 : s.r 8 = 0) (h9 : s.r 9 = 0) :
    Tail (VB64.decodeRaw [chr s 0, chr s 1]) 1 s (isa.runBlock decTwo s) := by
  rw [decTwo_split, Isa.runBlock_append, Isa.runBlock_append]
  obtain ⟨qe, qb, qm, qr, -⟩ := load_quad twoLoad (by decide) (by decide) (by decide) s hR (chr s 0) (chr s 1) 65 65
    (by simp only [twoLoad]; run; exact fill2 _ _)
  have q8 : (isa.runBlock decQuad (isa.runBlock twoLoad s)).r 8 = 0 := by
    rw [r_block [4] (is := decQuad) (by decide_alphabet) _ 8 (by decide),
      r_block [4, 5] (is := twoLoad) (by decide) s 8 (by decide), h8]
  have q9 : (isa.runBlock decQuad (isa.runBlock twoLoad s)).r 9 = 0 := by
    rw [r_block [4] (is := decQuad) (by decide_alphabet) _ 9 (by decide),
      r_block [4, 5] (is := twoLoad) (by decide) s 9 (by decide), h9]
  generalize isa.runBlock decQuad (isa.runBlock twoLoad s) = t at qe qb qm qr q8 q9 ⊢
  have f7 : (isa.runBlock twoFin t).r 7 = t.r 7 ||| (t.r 4 >>> (8 * 1) &&& 0xff) := by simp only [twoFin]; run
  have f5 := v_block [] (is := twoFin) (by decide) t 5 (by simp)
  have key : ([chr s 0, chr s 1, 65, 65].all qok = true ∧ byte (t.r 4) 1 = 0) ↔ twoOk (chr s 0) (chr s 1) = true := by
    simp only [List.all_cons, List.all_nil, qok_A, Bool.and_true, twoOk, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨a, b⟩, z⟩
      obtain ⟨-, b1, -⟩ := getD3 (qb (by simp [a, b, qok_A]))
      rw [b1, quadBytes_A2, quadBytes, qval_pad] at z
      exact ⟨⟨a, b⟩, (quad_zero _ _ 0).2.mp z⟩
    · rintro ⟨⟨a, b⟩, z⟩
      obtain ⟨-, b1, -⟩ := getD3 (qb (by simp [a, b, qok_A]))
      refine ⟨⟨a, b⟩, ?_⟩
      rw [b1, quadBytes_A2, quadBytes, qval_pad]; exact (quad_zero _ _ 0).2.mpr z
  have hdl : VB64.decodeRaw [chr s 0, chr s 1] = if twoOk (chr s 0) (chr s 1) then some (two (chr s 0) (chr s 1)) else none :=
    decodeRaw_two_eq _ _
  refine ⟨⟨[byte (t.r 4) 0], rfl, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simp only [twoFin]; run; rw [qm, qr 0 (by decide), add_ofNat_zero]; rfl
  · intro out ho
    rw [hdl] at ho
    split at ho
    · rename_i hok; cases ho
      have hq := (key.mpr hok).1
      obtain ⟨b0, -, -⟩ := getD3 (qb hq)
      refine ⟨by rw [b0, quadBytes_A2]; exact List.prefix_refl _, ?_⟩
      rw [r_block [0, 5, 7] (is := twoFin) (by decide) t 8 (by decide),
        r_block [0, 5, 7] (is := twoFin) (by decide) t 9 (by decide), q8, q9]
      simp [two]
    · cases ho
  · rw [errOf_r7 f7 f5, qe, ne_eq, byte_zero _ 1 (Or.inl rfl), not_or_zero key, hdl]
    cases twoOk (chr s 0) (chr s 1) <;> simp
  · simp only [twoFin]; run; rw [qr 0 (by decide)]
  · rw [r_block [0, 5, 7] (is := twoFin) (by decide) t 3 (by decide), qr 3 (by decide)]

theorem three_tail (s : State) (hR : DecRegs s) (h8 : s.r 8 = 0) (h9 : s.r 9 = 0) :
    Tail (VB64.decodeRaw [chr s 0, chr s 1, chr s 2]) 2 s (isa.runBlock decThree s) := by
  rw [decThree_split, Isa.runBlock_append, Isa.runBlock_append]
  obtain ⟨qe, qb, qm, qr, -⟩ := load_quad threeLoad (by decide) (by decide) (by decide) s hR (chr s 0) (chr s 1)
    (chr s 2) 65 (by simp only [threeLoad]; run; exact fill3 _ _ _)
  have q8 : (isa.runBlock decQuad (isa.runBlock threeLoad s)).r 8 = 0 := by
    rw [r_block [4] (is := decQuad) (by decide_alphabet) _ 8 (by decide),
      r_block [4, 5] (is := threeLoad) (by decide) s 8 (by decide), h8]
  have q9 : (isa.runBlock decQuad (isa.runBlock threeLoad s)).r 9 = 0 := by
    rw [r_block [4] (is := decQuad) (by decide_alphabet) _ 9 (by decide),
      r_block [4, 5] (is := threeLoad) (by decide) s 9 (by decide), h9]
  generalize isa.runBlock decQuad (isa.runBlock threeLoad s) = t at qe qb qm qr q8 q9 ⊢
  have f7 : (isa.runBlock threeFin t).r 7 = t.r 7 ||| (t.r 4 >>> (8 * 2) &&& 0xff) := by simp only [threeFin]; run
  have f5 := v_block [] (is := threeFin) (by decide) t 5 (by simp)
  have key : ([chr s 0, chr s 1, chr s 2, 65].all qok = true ∧ byte (t.r 4) 2 = 0) ↔
      threeOk (chr s 0) (chr s 1) (chr s 2) = true := by
    simp only [List.all_cons, List.all_nil, qok_A, Bool.and_true, threeOk, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨a, b, c⟩, z⟩
      obtain ⟨-, -, b2⟩ := getD3 (qb (by simp [a, b, c, qok_A]))
      rw [b2, quadBytes_A1, quadBytes, qval_pad] at z
      exact ⟨⟨⟨a, b⟩, c⟩, (quad_zero _ _ _).1.mp z⟩
    · rintro ⟨⟨⟨a, b⟩, c⟩, z⟩
      obtain ⟨-, -, b2⟩ := getD3 (qb (by simp [a, b, c, qok_A]))
      refine ⟨⟨a, b, c⟩, ?_⟩
      rw [b2, quadBytes_A1, quadBytes, qval_pad]; exact (quad_zero _ _ _).1.mpr z
  have hdl : VB64.decodeRaw [chr s 0, chr s 1, chr s 2] = if threeOk (chr s 0) (chr s 1) (chr s 2)
      then some (three (chr s 0) (chr s 1) (chr s 2)) else none := decodeRaw_three_eq _ _ _
  refine ⟨⟨[byte (t.r 4) 0, byte (t.r 4) 1], rfl, ?_, ?_⟩, ?_, ?_, ?_⟩
  · simp only [threeFin]; run; rw [qm, qr 0 (by decide), add_ofNat_zero]; rfl
  · intro out ho
    rw [hdl] at ho
    split at ho
    · rename_i hok; cases ho
      have hq := (key.mpr hok).1
      obtain ⟨b0, b1, -⟩ := getD3 (qb hq)
      refine ⟨by rw [b0, b1, quadBytes_A1]; exact List.prefix_refl _, ?_⟩
      rw [r_block [0, 5, 7] (is := threeFin) (by decide) t 8 (by decide),
        r_block [0, 5, 7] (is := threeFin) (by decide) t 9 (by decide), q8, q9]
      simp [three]
    · cases ho
  · rw [errOf_r7 f7 f5, qe, ne_eq, byte_zero _ 2 (Or.inr rfl), not_or_zero key, hdl]
    cases threeOk (chr s 0) (chr s 1) (chr s 2) <;> simp
  · simp only [threeFin]; run; rw [qr 0 (by decide)]
  · rw [r_block [0, 5, 7] (is := threeFin) (by decide) t 3 (by decide), qr 3 (by decide)]

/-! ### The padded quad -/

def lastLoad : List Instr :=
  [ ldb 5 1 3, eqi 8 5 61, ldb 6 1 2, eqi 9 6 61, and 9 9 8,
    shli 10 8 2, add 5 5 10, shli 4 5 24,
    shli 10 9 2, add 6 6 10, shli 6 6 16, or 4 4 6,
    ldb 5 1 1, shli 5 5 8, or 4 4 5, ldb 5 1 0, or 4 4 5 ]
/-- The bytes that pads discard must be zero. -/
def padChecks : List Instr := checkByte 2 8 ++ checkByte 1 9
theorem decLast_split : decLast = lastLoad ++ decQuad ++ padChecks ++ store3 ++ [ addi 0 0 3 ] := by
  simp only [decLast, lastLoad, padChecks, List.append_assoc]

/-- A pad reads as `A`. -/
def orA (p : Bool) (c : Byte) : Byte := if p then 65 else c
def flag (p : Bool) : BitVec 32 := if p then 1 else 0
abbrev p3 (s : State) : Bool := decide (chr s 3 = padChar)
abbrev p2 (s : State) : Bool := decide (chr s 2 = padChar) && p3 s

theorem pad_bits (c0 c1 c2 c3 : Byte) :
    let f3 : BitVec 32 := if c3.setWidth 32 = BitVec.ofNat 32 61 then 1 else 0
    let f2 : BitVec 32 := (if c2.setWidth 32 = BitVec.ofNat 32 61 then 1 else 0) &&& f3
    f3 = flag (decide (c3 = 61)) ∧ f2 = flag (decide (c2 = 61) && decide (c3 = 61)) ∧
    ((c3.setWidth 32 + f3 <<< 2) <<< 24 ||| (c2.setWidth 32 + f2 <<< 2) <<< 16 ||| c1.setWidth 32 <<< 8 |||
      c0.setWidth 32 : BitVec 32) =
      orA (decide (c3 = 61)) c3 ++ orA (decide (c2 = 61) && decide (c3 = 61)) c2 ++ c1 ++ c0 := by
  have e : ∀ c : Byte, (c.setWidth 32 = BitVec.ofNat 32 61) ↔ c = 61 := by
    intro c; constructor <;> intro h <;> bv_decide
  simp only [e]
  by_cases h3 : c3 = 61 <;> by_cases h2 : c2 = 61 <;> simp only [h3, h2, if_true, if_false, decide_true,
    decide_false, Bool.and_true, Bool.and_false, Bool.true_and, Bool.false_and, flag, orA, Bool.false_eq_true] <;>
    refine ⟨?_, ?_, ?_⟩ <;> bv_decide

theorem check_r7 (t : State) : let u := isa.runBlock padChecks t
    u.r 7 = t.r 7 ||| ((t.r 4 >>> (8 * 2) &&& (0xff : BitVec 32)) &&& ((0 : BitVec 32) - t.r 8)) |||
      ((t.r 4 >>> (8 * 1) &&& (0xff : BitVec 32)) &&& ((0 : BitVec 32) - t.r 9)) := by
  simp only [padChecks, checkByte]; run

theorem mask_zero (x : BitVec 32) (p : Bool) : (x &&& (0 - flag p) = 0) ↔ (p = true → x = 0) := by
  cases p <;> simp [flag] <;> bv_decide

theorem last_tail (s : State) (hR : DecRegs s) :
    Tail (decodeLast (chr s 0) (chr s 1) (chr s 2) (chr s 3)) 3 s (isa.runBlock decLast s) := by
  rw [decLast_split, Isa.runBlock_append, Isa.runBlock_append, Isa.runBlock_append, Isa.runBlock_append]
  obtain ⟨f3, f2, f4⟩ := pad_bits (chr s 0) (chr s 1) (chr s 2) (chr s 3)
  have hpad : padChar = 61 := padChar_eq
  obtain ⟨qe, qb, qm, qr, qs⟩ := load_quad lastLoad (by decide) (by decide) (by decide) s hR (chr s 0) (chr s 1)
    (orA (p2 s) (chr s 2)) (orA (p3 s) (chr s 3)) (by
      simp only [lastLoad, p2, p3, hpad]; run; rw [← f4])
  have q8 : (isa.runBlock decQuad (isa.runBlock lastLoad s)).r 8 = flag (p3 s) := by
    rw [qs 8 (by decide)]; simp only [lastLoad, p3, hpad]; run; exact f3
  have q9 : (isa.runBlock decQuad (isa.runBlock lastLoad s)).r 9 = flag (p2 s) := by
    rw [qs 9 (by decide)]; simp only [lastLoad, p2, p3, hpad]; run; exact f2
  generalize isa.runBlock decQuad (isa.runBlock lastLoad s) = t at qe qb qm qr q8 q9 ⊢
  have c7 := check_r7 t
  have cr := fun r hr => r_block [5, 6, 7] (is := padChecks) (by decide) t r hr
  have cv : (isa.runBlock padChecks t).v = t.v := by
    funext r; exact v_block [] (by decide) t r (by simp)
  have cm : (isa.runBlock padChecks t).mem = t.mem := mem_block (by decide) t
  generalize isa.runBlock padChecks t = u at c7 cr cv cm ⊢
  have sm := store3_mem u
  have sr := store3_r u
  have sv := store3_v u
  generalize isa.runBlock store3 u = w at sm sr sv ⊢
  have ar := fun r hr => r_block [0] (is := [addi 0 0 3]) (by decide) w r hr
  have av := v_block [] (is := [addi 0 0 3]) (by decide) w 5 (by simp)
  have e7 : (isa.runBlock [addi 0 0 3] w).r 7 = t.r 7 |||
      (((t.r 4 >>> (8 * 2) &&& (0xff : BitVec 32)) &&& ((0 : BitVec 32) - flag (p3 s))) |||
        ((t.r 4 >>> (8 * 1) &&& (0xff : BitVec 32)) &&& ((0 : BitVec 32) - flag (p2 s)))) := by
    rw [ar 7 (by decide), sr 7 (by decide), c7, q8, q9, BitVec.or_assoc]
  have e5 : (isa.runBlock [addi 0 0 3] w).v 5 = t.v 5 := by rw [av, sv, cv]
  have e8 : (isa.runBlock [addi 0 0 3] w).r 8 = flag (p3 s) := by rw [ar 8 (by decide), sr 8 (by decide), cr 8 (by decide), q8]
  have e9 : (isa.runBlock [addi 0 0 3] w).r 9 = flag (p2 s) := by rw [ar 9 (by decide), sr 9 (by decide), cr 9 (by decide), q9]
  have err0 : errOf (isa.runBlock [addi 0 0 3] w) ↔
      errOf t ∨ ¬((p3 s = true → byte (t.r 4) 2 = 0) ∧ (p2 s = true → byte (t.r 4) 1 = 0)) := by
    rw [errOf_r7 e7 e5, ne_eq]
    have : ∀ a b : BitVec 32, (a ||| b = 0) ↔ a = 0 ∧ b = 0 := by
      intro a b; constructor
      · intro h; constructor <;> bv_decide
      · rintro ⟨rfl, rfl⟩; rfl
    rw [this, mask_zero, mask_zero, byte_zero _ 2 (Or.inr rfl), byte_zero _ 1 (Or.inl rfl)]
  -- Which of the three shapes the quad has, and what it decodes to.
  have shape : ∃ (ok : Bool) (out : List Byte),
      decodeLast (chr s 0) (chr s 1) (chr s 2) (chr s 3) = (if ok then some out else none) ∧
      (([chr s 0, chr s 1, orA (p2 s) (chr s 2), orA (p3 s) (chr s 3)].all qok = true ∧
        (p3 s = true → byte (t.r 4) 2 = 0) ∧ (p2 s = true → byte (t.r 4) 1 = 0)) ↔ ok = true) ∧
      (ok = true → out <+: [byte (t.r 4) 0, byte (t.r 4) 1, byte (t.r 4) 2] ∧
        BitVec.ofNat 32 3 - flag (p3 s) - flag (p2 s) = BitVec.ofNat 32 out.length) := by
    by_cases h3 : chr s 3 = padChar
    · by_cases h2 : chr s 2 = padChar
      · have e3 : p3 s = true := by simp [p3, h3]
        have e2 : p2 s = true := by simp [p2, h2, e3]
        rw [e3, e2] at qb ⊢
        simp only [orA, if_true] at qb ⊢
        refine ⟨twoOk (chr s 0) (chr s 1), two (chr s 0) (chr s 1), ?_, ?_, ?_⟩
        · rw [h3, h2, ← decodeRaw_two]; exact decodeRaw_two_eq _ _
        · simp only [List.all_cons, List.all_nil, qok_A, Bool.and_true, twoOk, Bool.and_eq_true, decide_eq_true_eq,
            forall_const]
          constructor
          · rintro ⟨⟨a, b⟩, -, z⟩
            obtain ⟨-, b1, -⟩ := getD3 (qb (by simp [a, b, qok_A]))
            rw [b1, quadBytes_A2, quadBytes, qval_pad] at z
            exact ⟨⟨a, b⟩, (quad_zero _ _ 0).2.mp z⟩
          · rintro ⟨⟨a, b⟩, z⟩
            obtain ⟨-, b1, b2⟩ := getD3 (qb (by simp [a, b, qok_A]))
            refine ⟨⟨a, b⟩, ?_, ?_⟩
            · rw [b2, quadBytes_A2, quadBytes, qval_pad]; exact (quad_zero _ _ 0).1.mpr rfl
            · rw [b1, quadBytes_A2, quadBytes, qval_pad]; exact (quad_zero _ _ 0).2.mpr z
        · intro hok
          simp only [twoOk, Bool.and_eq_true] at hok
          rw [qb (by simp [hok.1.1, hok.1.2, qok_A]), quadBytes_A2]
          exact ⟨List.take_prefix _ _, by simp [flag, two]⟩
      · have e3 : p3 s = true := by simp [p3, h3]
        have e2 : p2 s = false := by simp [p2, h2]
        rw [e3, e2] at qb ⊢
        simp only [orA, if_true, if_false, Bool.false_eq_true] at qb ⊢
        refine ⟨threeOk (chr s 0) (chr s 1) (chr s 2), three (chr s 0) (chr s 1) (chr s 2), ?_, ?_, ?_⟩
        · have := decodeRaw_three (chr s 0) (chr s 1) (chr s 2)
          rw [if_neg h2] at this
          rw [h3, ← this]; exact decodeRaw_three_eq _ _ _
        · simp only [List.all_cons, List.all_nil, qok_A, Bool.and_true, threeOk, Bool.and_eq_true, decide_eq_true_eq,
            forall_const, false_implies, and_true]
          constructor
          · rintro ⟨⟨a, b, c⟩, z⟩
            obtain ⟨-, -, b2⟩ := getD3 (qb (by simp [a, b, c, qok_A]))
            rw [b2, quadBytes_A1, quadBytes, qval_pad] at z
            exact ⟨⟨⟨a, b⟩, c⟩, (quad_zero _ _ _).1.mp z⟩
          · rintro ⟨⟨⟨a, b⟩, c⟩, z⟩
            obtain ⟨-, -, b2⟩ := getD3 (qb (by simp [a, b, c, qok_A]))
            refine ⟨⟨a, b, c⟩, ?_⟩
            rw [b2, quadBytes_A1, quadBytes, qval_pad]; exact (quad_zero _ _ _).1.mpr z
        · intro hok
          simp only [threeOk, Bool.and_eq_true] at hok
          rw [qb (by simp [hok.1.1.1, hok.1.1.2, hok.1.2, qok_A]), quadBytes_A1]
          exact ⟨List.take_prefix _ _, by simp [flag, three]⟩
    · have e3 : p3 s = false := by simp [p3, h3]
      have e2 : p2 s = false := by simp [p2, h3]
      rw [e3, e2] at qb ⊢
      simp only [orA, if_false, Bool.false_eq_true] at qb ⊢
      refine ⟨[chr s 0, chr s 1, chr s 2, chr s 3].all qok, quadBytes (chr s 0) (chr s 1) (chr s 2) (chr s 3), ?_, ?_, ?_⟩
      · rw [decodeLast, if_neg h3, decodeQuad_eq]; simp [Bool.and_assoc]
      · simp
      · intro hok
        rw [qb hok]
        exact ⟨List.prefix_refl _, by simp [flag]⟩
  obtain ⟨ok, out, hdl, hok, hout⟩ := shape
  refine ⟨⟨[byte (t.r 4) 0, byte (t.r 4) 1, byte (t.r 4) 2], rfl, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [mem_block (is := [addi 0 0 3]) (by decide), sm, cm, qm, cr 0 (by decide), qr 0 (by decide), cr 4 (by decide)]
  · intro o ho
    rw [hdl] at ho
    cases ok
    · cases ho
    · cases ho; rw [e8, e9]; exact hout rfl
  · rw [err0, qe, hdl, not_or_zero (x := (p3 s = true → byte (t.r 4) 2 = 0) ∧ (p2 s = true → byte (t.r 4) 1 = 0)) hok]
    cases ok <;> simp
  · run; rw [sr 0 (by decide), cr 0 (by decide), qr 0 (by decide)]
  · rw [ar 3 (by decide), sr 3 (by decide), cr 3 (by decide), qr 3 (by decide)]

/-! ## The loops -/

/-- Caller obligations: buffers do not wrap and the output (of capacity
    `decCap pad n`) does not overlap the input. -/
structure DecPre (pad : Bool) (s : State) : Prop where
  src : (s.r 1).toNat + (s.r 2).toNat < 2 ^ 32
  dst : (s.r 0).toNat + decCap pad (s.r 2).toNat < 2 ^ 32
  disj : (s.r 0).toNat + decCap pad (s.r 2).toNat ≤ (s.r 1).toNat ∨
         (s.r 1).toNat + (s.r 2).toNat ≤ (s.r 0).toNat

/-- `j` chars are done. The loops leave at least `r` for the final group. -/
structure DecInv (r : Nat) (s₀ : State) (j : Nat) (W : List Byte) (s : State) : Prop where
  regs : DecRegs s
  mod4 : j % 4 = 0
  le : j + r ≤ (s₀.r 2).toNat
  r0 : s.r 0 = s₀.r 0 + BitVec.ofNat 32 (j / 4 * 3)
  r1 : s.r 1 = s₀.r 1 + BitVec.ofNat 32 j
  r2 : s.r 2 = BitVec.ofNat 32 ((s₀.r 2).toNat - j)
  r3 : s.r 3 = s₀.r 0
  r8 : s.r 8 = 0
  r9 : s.r 9 = 0
  wlen : W.length = j / 4 * 3
  mem : s.mem = s₀.mem.write (s₀.r 0) W
  wok : ((inp s₀).take j).all qok = true → W = VB64.decodeBody ((inp s₀).take j)
  err : errOf s ↔ ((inp s₀).take j).all qok = false

theorem dec_read {pad : Bool} {r : Nat} {s₀ s : State} {j c : Nat} {W : List Byte} (hp : DecPre pad s₀)
    (hI : DecInv r s₀ j W s) (hc : j + c ≤ (s₀.r 2).toNat) :
    s.mem.read (s.r 1) c = ((inp s₀).drop j).take c := by
  have hcap := decCap_ge pad (s₀.r 2).toNat
  have hm := hI.mod4
  rw [hI.mem, hI.r1, read_write_disjoint, read_sub _ _ _ _ _ hc]
  · rw [toNat_add_of_lt32 (by have := hp.src; omega)]; have := hp.src; omega
  · have := hp.dst; rw [hI.wlen]; omega
  · rw [toNat_add_of_lt32 (by have := hp.src; omega), hI.wlen]; have := hp.disj; omega

theorem all_take_add' (l : List Byte) (j c : Nat) :
    (l.take (j + c)).all qok = ((l.take j).all qok && ((l.drop j).take c).all qok) := by
  rw [List.take_add, List.all_append]

theorem dec_advance {pad : Bool} {r : Nat} {s₀ s s' : State} {j c : Nat} {W : List Byte} (hp : DecPre pad s₀)
    (hI : DecInv r s₀ j W s) (hc4 : c % 4 = 0) (hc : j + c + r ≤ (s₀.r 2).toNat) (hS : DecStep c s s') :
    ∃ W', DecInv r s₀ (j + c) W' s' := by
  have hn := (s₀.r 2).isLt
  have hm := hI.mod4
  have hcap := decCap_ge pad (s₀.r 2).toNat
  have hrd := dec_read hp hI (c := c) (by omega)
  obtain ⟨out, hlen, hmem, hok⟩ := hS.mem
  refine ⟨W ++ out, decRegs_of hS.kept.v hI.regs, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hS.r0, hI.r0, BitVec.add_assoc, ofNat_add_ofNat32]; congr 2; omega
  · rw [hS.r1, hI.r1, BitVec.add_assoc, ofNat_add_ofNat32]
  · rw [hS.r2, hI.r2, ofNat_sub_ofNat32 _ _ (by omega) (by omega)]; congr 1; omega
  · rw [hS.kept.r3, hI.r3]
  · rw [hS.kept.r8, hI.r8]
  · rw [hS.kept.r9, hI.r9]
  · rw [List.length_append, hI.wlen, hlen]; omega
  · rw [hmem, hI.r0, hI.mem, ← hI.wlen, write_append]
    rw [hlen, hI.wlen]; have := hp.dst; omega
  · intro hall
    rw [all_take_add', Bool.and_eq_true] at hall
    rw [List.take_add, decodeBody_append _ _ (by simp; omega), ← hI.wok hall.1, hok (by rw [hrd]; exact hall.2), hrd]
  · rw [all_take_add', ← hrd, Bool.and_eq_false_iff, ← hI.err, hS.err]

theorem dec_loop {pad : Bool} {r : Nat} (body : List Instr) (c : Nat) (hc0 : 0 < c) (hc4 : c % 4 = 0) (h32 : c + r < 2 ^ 32)
    (hbody : ∀ s, DecRegs s → DecStep c s (isa.runBlock body s)) {s₀ : State} (hp : DecPre pad s₀) {s : State}
    (h : ∃ j W, DecInv r s₀ j W s) :
    isa.Terminates (.while (.geu 2 (c + r)) (.block body)) s
      (fun s => ∃ j W, DecInv r s₀ j W s ∧ (s₀.r 2).toNat - j < c + r) := by
  have hn := (s₀.r 2).isLt
  obtain ⟨j, W, hI⟩ := h
  refine (Isa.while_rule (M := isa) (fun k t => ∃ W, DecInv r s₀ (j + c * k) W t) ((s₀.r 2).toNat + 1) ?_ ?_ 0 s
    ⟨W, by simpa using hI⟩).mono ?_
  · rintro k t ⟨W, hI⟩ ht
    have := hI.le
    have : k ≤ c * k := Nat.le_mul_of_pos_left k hc0
    omega
  · rintro k t ⟨W, hI⟩ ht
    rw [test_geu h32 (by omega) hI.r2] at ht; simp at ht
    apply Isa.block_rule
    obtain ⟨W', hW⟩ := dec_advance hp hI hc4 (by have := hI.le; omega) (hbody t hI.regs)
    exact ⟨W', by rwa [show j + c * (k + 1) = j + c * k + c by rw [Nat.mul_succ]; omega]⟩
  · rintro t ⟨k, ⟨W, hk⟩, ht⟩
    refine ⟨_, _, hk, ?_⟩
    rw [test_geu h32 (by omega) hk.r2] at ht; simp at ht; omega

/-! ## Finishing -/

/-- State before the epilogue: what was written, and what the epilogue needs. -/
def FinalPre (pad : Bool) (s₀ s : State) : Prop :=
  ∃ W : List Byte, W.length ≤ decCap pad (s₀.r 2).toNat ∧ s.mem = s₀.mem.write (s₀.r 0) W ∧ s.r 3 = s₀.r 0 ∧
    match dec pad (inp s₀) with
    | some out => out <+: W ∧ ¬errOf s ∧ s.r 0 - s.r 3 - s.r 8 - s.r 9 = BitVec.ofNat 32 out.length
    | none => errOf s

theorem tail_finish {pad : Bool} {r : Nat} {s₀ s s' : State} {j len : Nat} {W t : List Byte} {dl : Option (List Byte)}
    (hp : DecPre pad s₀) (hI : DecInv r s₀ j W s) (hj : j + t.length = (s₀.r 2).toNat)
    (hr : s.mem.read (s.r 1) t.length = t)
    (hd : ∀ body : List Byte, body.length % 4 = 0 → dec pad (body ++ t) =
      if body.all qok then dl.map (VB64.decodeBody body ++ ·) else none)
    (hl : j / 4 * 3 + len ≤ decCap pad (s₀.r 2).toNat) (hT : Tail dl len s s') : FinalPre pad s₀ s' := by
  have hn := (s₀.r 2).isLt
  have hm := hI.mod4
  have hrd := dec_read hp hI (c := t.length) (by omega)
  rw [hr, List.take_of_length_le (by simp; omega)] at hrd
  have hsplit : inp s₀ = (inp s₀).take j ++ t := by
    conv => lhs; rw [← List.take_append_drop j (inp s₀), ← hrd]
  have hdec := hd ((inp s₀).take j) (by simp; omega)
  rw [← hsplit] at hdec
  obtain ⟨B, hB, hmem, hout⟩ := hT.mem
  refine ⟨W ++ B, by rw [List.length_append, hI.wlen, hB]; exact hl, ?_, by rw [hT.r3, hI.r3], ?_⟩
  · rw [hmem, hI.r0, hI.mem, ← hI.wlen, write_append]
    rw [hI.wlen, hB]; have := hp.dst; omega
  · rw [hdec]
    cases hall : ((inp s₀).take j).all qok
    · simp only [if_false, Bool.false_eq_true]
      exact hT.err.mpr (Or.inl (hI.err.mpr hall))
    · simp only [if_true]
      have hok : ¬errOf s := fun h => by have := hI.err.mp h; simp [hall] at this
      cases dl with
      | none => exact hT.err.mpr (Or.inr rfl)
      | some o =>
        obtain ⟨hpre, hlen⟩ := hout o rfl
        simp only [Option.map_some]
        refine ⟨by rw [hI.wok hall, List.prefix_append_right_inj]; exact hpre, fun h => ?_, ?_⟩
        · rcases hT.err.mp h with h | h
          · exact hok h
          · cases h
        · rw [hT.r0, hT.r3, hI.r0, hI.r3, List.length_append, decodeBody_length, List.length_take,
            Nat.min_eq_left (by simp; omega), ← ofNat_add_ofNat32, ← hlen]
          generalize BitVec.ofNat 32 (j / 4 * 3) = a
          generalize BitVec.ofNat 32 len = b
          generalize s₀.r 0 = d; generalize s'.r 8 = e; generalize s'.r 9 = f
          bv_decide

theorem any_iff (v : V) : (List.finRange 16).any (fun i => v i != 0) = true ↔ ∃ i, v i ≠ 0 := by
  simp [List.any_eq_true, List.mem_finRange]

theorem final_r0 (s : State) : (isa.runBlock decodeFinal s).r 0 =
    (s.r 0 - s.r 3 - s.r 8 - s.r 9) |||
      (0 - (if s.r 7 ||| (if (List.finRange 16).any (fun i => s.v 5 i != 0) then 1 else 0) = 0 then 0 else 1)) := by
  simp only [decodeFinal]; run

theorem final_ok {pad : Bool} {s₀ s : State} (h : FinalPre pad s₀ s) :
    ∃ W : List Byte, W.length ≤ decCap pad (s₀.r 2).toNat ∧
      (isa.runBlock decodeFinal s).mem = s₀.mem.write (s₀.r 0) W ∧
      match dec pad (inp s₀) with
      | some out => out <+: W ∧ (isa.runBlock decodeFinal s).r 0 = BitVec.ofNat 32 out.length
      | none => (isa.runBlock decodeFinal s).r 0 = BitVec.allOnes 32 := by
  obtain ⟨W, hl, hm, h3, hd⟩ := h
  refine ⟨W, hl, by rw [mem_block (by decide), hm], ?_⟩
  have key : (s.r 7 ||| (if (List.finRange 16).any (fun i => s.v 5 i != 0) then 1 else 0) = 0) ↔ ¬errOf s := by
    unfold errOf
    rw [← any_iff]
    generalize s.r 7 = x
    cases (List.finRange 16).any (fun i => s.v 5 i != 0) <;>
      simp only [if_true, if_false, Bool.false_eq_true, or_false, or_true, not_true, Classical.not_not, ne_eq, iff_false]
    · constructor <;> intro h <;> bv_decide
    · bv_decide
  revert hd
  rw [final_r0]
  cases dec pad (inp s₀) with
  | none =>
    intro he
    rw [if_neg (fun z => (key.mp z) he)]
    bv_decide
  | some out =>
    rintro ⟨hp, hn, hx⟩
    refine ⟨hp, ?_⟩
    rw [if_pos (key.mpr hn), hx]; simp

/-! ## The whole functions -/

theorem setup_spec (s₀ : State) : let t := isa.runBlock decSetup s₀
    t.r 0 = s₀.r 0 ∧ t.r 1 = s₀.r 1 ∧ t.r 2 = s₀.r 2 ∧ t.r 3 = s₀.r 0 ∧ t.r 8 = 0 ∧ t.r 9 = 0 ∧
    t.mem = s₀.mem ∧ ¬errOf t ∧ t.v 15 = vecOf (splat 65) := by
  have h7 : (isa.runBlock decSetup s₀).r 7 = 0 := by simp only [decSetup]; run
  have h5 : (isa.runBlock decSetup s₀).v 5 = vecOf (splat 0) := by simp only [decSetup]; run
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, mem_block (by decide) s₀, ?_, ?_⟩
  · simp only [decSetup]; run
  · simp only [decSetup]; run
  · simp only [decSetup]; run
  · simp only [decSetup]; run
  · simp only [decSetup]; run
  · simp only [decSetup]; run
  · unfold errOf; rw [h7, h5]; simp [vecOf_splat]
  · simp only [decSetup]; run

theorem dec_init {r : Nat} (s₀ : State) (hr : r ≤ (s₀.r 2).toNat) :
    DecInv r s₀ 0 [] (isa.runBlock decConsts (isa.runBlock decSetup s₀)) := by
  obtain ⟨h0, h1, h2, h3, h8, h9, hm, he, h15⟩ := setup_spec s₀
  generalize isa.runBlock decSetup s₀ = t at h0 h1 h2 h3 h8 h9 hm he h15 ⊢
  have cr := fun r => r_block [] (is := decConsts) (by decide_alphabet) t r (by simp)
  have cv := fun k hk => v_block [6, 7, 8, 9, 10, 11, 12, 13, 14] (is := decConsts) (by decide_alphabet) t k hk
  refine ⟨?_, rfl, by omega, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · constructor
    case c15 => rw [cv 15 (by decide), h15]
    all_goals (simp only [decConsts]; run)
  · rw [cr, h0]; simp
  · rw [cr, h1]; simp
  · rw [cr, h2]; simp
  · rw [cr, h3]
  · rw [cr, h8]
  · rw [cr, h9]
  · rw [mem_block (by decide_alphabet), hm, write_nil]
  · intro _; simp [VB64.decodeBody]
  · have : ¬errOf (isa.runBlock decConsts t) := by
      unfold errOf at he ⊢; rw [cr, cv 5 (by decide)]; exact he
    simp [this]

/-- Functional correctness of `vb64_decode`. Its final memory differs only
    within the destination's capacity. On valid input it writes the spec's
    decoding at dst and returns its length. On invalid input
    (`VB64.decode` gives `none`) it returns all ones (-1). -/
theorem decode_correct (s₀ : State) (hp : DecPre true s₀) :
    isa.Terminates decode s₀ (fun s' =>
      ∃ W : List Byte, W.length ≤ decCap true (s₀.r 2).toNat ∧ s'.mem = s₀.mem.write (s₀.r 0) W ∧
        match VB64.decode (s₀.mem.read (s₀.r 1) (s₀.r 2).toNat) with
        | some out => out <+: W ∧ s'.r 0 = BitVec.ofNat 32 out.length
        | none => s'.r 0 = BitVec.allOnes 32) := by
  have hn := (s₀.r 2).isLt
  have hcap : decCap true (s₀.r 2).toNat = (s₀.r 2).toNat / 4 * 3 := rfl
  apply Isa.seq_rule (FinalPre true s₀) _ (fun s h => Isa.block_rule (final_ok h))
  obtain ⟨h0, h1, h2, h3, h8, h9, hm, he, -⟩ := setup_spec s₀
  apply Isa.seq_rule (fun s => s = isa.runBlock decSetup s₀) (Isa.block_rule rfl)
  rintro s rfl
  have hx2 : (isa.runBlock decSetup s₀).r 2 = BitVec.ofNat 32 (s₀.r 2).toNat := by rw [h2]; simp
  apply Isa.ite_rule <;> intro ha <;> rw [test_aligned4 hn hx2] at ha <;> simp at ha
  · apply Isa.ite_rule <;> intro hz <;> rw [test_eqi (by omega) hn hx2] at hz <;> simp at hz
    · apply Isa.block_rule
      show FinalPre true s₀ (isa.runBlock decSetup s₀)
      have hi : inp s₀ = [] := by simp [inp, Arm32.Mem32.read, hz]
      refine ⟨[], by simp, by rw [hm, write_nil], h3, ?_⟩
      rw [hi, show dec true [] = some [] by simp [dec, VB64.decode]]; exact ⟨List.prefix_refl _, he, by rw [h0, h3, h8, h9]; simp⟩
    · apply Isa.seq_rule (fun s => DecInv 4 s₀ 0 [] s) (Isa.block_rule (dec_init s₀ (by omega)))
      intro s₁ i₁
      apply Isa.seq_rule _ (dec_loop (r := 4) decVecBody 16 (by omega) rfl (by omega) decVec_step hp ⟨_, _, i₁⟩)
      rintro s₂ ⟨j, W, i₂, -⟩
      apply Isa.seq_rule _ (dec_loop (r := 4) decGroupBody 4 (by omega) rfl (by omega) decGroup_step hp ⟨_, _, i₂⟩)
      rintro s ⟨j, W, hI, hlt⟩
      have hle := hI.le; have hm4 := hI.mod4
      apply Isa.block_rule
      refine tail_finish (t := [chr s 0, chr s 1, chr s 2, chr s 3]) hp hI (by simp; omega) (read4 s) ?_ ?_
        (last_tail s hI.regs)
      · intro body hb; exact decode_split body hb _ _ _ _
      · rw [hcap]; omega
  · apply Isa.block_rule
    have hnone : dec true (inp s₀) = none := decode_mod _ (by simpa using ha)
    obtain ⟨B, hB, hmem, -⟩ := (bad_tail (isa.runBlock decSetup s₀)).mem
    have hB0 : B = [] := List.length_eq_zero_iff.mp hB
    subst hB0
    refine ⟨[], by simp, by rw [hmem, hm, write_nil, write_nil], by rw [(bad_tail _).r3, h3], ?_⟩
    rw [hnone]; exact (bad_tail _).err.mpr (Or.inr rfl)

theorem read3' (s : State) : s.mem.read (s.r 1) 3 = [chr s 0, chr s 1, chr s 2] := read3 s
theorem read2' (s : State) : s.mem.read (s.r 1) 2 = [chr s 0, chr s 1] := read2 s

/-- Functional correctness of `vb64url_decode`, with the URL-safe alphabet.
    The capacity is now exactly the length that valid input decodes to. -/
theorem decodeRaw_correct (s₀ : State) (hp : DecPre false s₀) :
    isa.Terminates decodeRaw s₀ (fun s' =>
      ∃ W : List Byte, W.length ≤ decCap false (s₀.r 2).toNat ∧ s'.mem = s₀.mem.write (s₀.r 0) W ∧
        match VB64.decodeRaw (s₀.mem.read (s₀.r 1) (s₀.r 2).toNat) with
        | some out => out <+: W ∧ s'.r 0 = BitVec.ofNat 32 out.length
        | none => s'.r 0 = BitVec.allOnes 32) := by
  have hn := (s₀.r 2).isLt
  have hcap : decCap false (s₀.r 2).toNat = (s₀.r 2).toNat / 4 * 3 + ((s₀.r 2).toNat % 4 - 1) := rfl
  apply Isa.seq_rule (FinalPre false s₀) _ (fun s h => Isa.block_rule (final_ok h))
  apply Isa.seq_rule (fun s => s = isa.runBlock decSetup s₀) (Isa.block_rule rfl)
  rintro s rfl
  apply Isa.seq_rule (fun s => DecInv 0 s₀ 0 [] s) (Isa.block_rule (dec_init s₀ (Nat.zero_le _)))
  intro s₁ i₁
  apply Isa.seq_rule _ (dec_loop (r := 0) decVecBody 16 (by omega) rfl (by omega) decVec_step hp ⟨_, _, i₁⟩)
  rintro s₂ ⟨j, W, i₂, -⟩
  apply Isa.seq_rule _ (dec_loop (r := 0) decGroupBody 4 (by omega) rfl (by omega) decGroup_step hp ⟨_, _, i₂⟩)
  rintro s ⟨j, W, hI, hlt⟩
  have hle := hI.le; have hm4 := hI.mod4
  have split := fun (t : List Byte) (body : List Byte) (hb : body.length % 4 = 0) => decodeRaw_split body t hb
  apply Isa.ite_rule <;> intro e3 <;> rw [test_eqi (by omega) (by omega) hI.r2] at e3 <;> simp at e3
  · apply Isa.block_rule
    exact tail_finish (t := [chr s 0, chr s 1, chr s 2]) hp hI (by simp; omega) (read3' s) (split _)
      (by rw [hcap]; omega) (three_tail s hI.regs hI.r8 hI.r9)
  apply Isa.ite_rule <;> intro e2 <;> rw [test_eqi (by omega) (by omega) hI.r2] at e2 <;> simp at e2
  · apply Isa.block_rule
    exact tail_finish (t := [chr s 0, chr s 1]) hp hI (by simp; omega) (read2' s) (split _)
      (by rw [hcap]; omega) (two_tail s hI.regs hI.r8 hI.r9)
  apply Isa.ite_rule <;> intro e1 <;> rw [test_eqi (by omega) (by omega) hI.r2] at e1 <;> simp at e1
  · apply Isa.block_rule
    exact tail_finish (t := [chr s 0]) hp hI (by simp; omega) (read1 s) (split _) (by rw [hcap]; omega) (bad_tail s)
  · apply Isa.block_rule
    exact tail_finish (t := []) hp hI (by simp; omega) (by simp [Arm32.Mem32.read]) (split _) (by rw [hcap]; omega)
      (no_tail s hI.r8 hI.r9)

end VB64.Wasm
