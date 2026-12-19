import VB64.X86_32.DecodeMain

/-! # i686 decode without padding

The loops are those of the padded decoders. Only the last one to three chars differ. -/

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace VB64.X86_32
open Instr

variable [A : Alphabet]

/-! ## The leftover chars -/

/-- The state after `xorEax` and some `decChar`s: group `g` in eax, error flags `e` in edx. -/
structure Chars (g e : BitVec 32) (s s' : State) : Prop where
  ax : s'.r eax = g
  dx : s'.r edx = s.r edx ||| e
  r : ∀ r, r ∉ [eax, ecx, ebx, edx] → s'.r r = s.r r
  mem : s'.mem = s.mem

theorem chars_zero (s : State) : Chars 0 0 s (isa.runBlock xorEax s) :=
  ⟨xorEax_eax s, by rw [xorEax_r _ _ (by decide)]; simp,
   fun r hr => xorEax_r s r (fun h => hr (by simp at h; simp [h])), xorEax_mem s⟩

theorem Chars.next {g e : BitVec 32} {s s1 : State} (h : Chars g e s s1) (k : Nat) :
    Chars (dstep g (cw (dchr s k))) (e ||| fl (dstep g (cw (dchr s k)))) s (isa.runBlock (decChar k) s1) := by
  have hc : dchr s1 k = dchr s k := by simp only [dchr, h.mem, h.r esi (by decide)]
  exact ⟨by rw [decChar_eax, h.ax, hc], by rw [decChar_edx, h.ax, h.dx, hc, BitVec.or_assoc],
    fun r hr => by rw [decChar_r _ _ r hr, h.r r hr],
    by rw [decChar_mem, h.mem]⟩

/-- The three-char group, as `lA1` is the two-char one. -/
def rA2 (c0 c1 c2 : Byte) : BitVec 32 := dstep (lA1 c0 c1) (cw c2)

theorem two_chars (s : State) : Chars (lA1 (dchr s 0) (dchr s 1))
    (0 ||| fl (lA0 (dchr s 0)) ||| fl (lA1 (dchr s 0) (dchr s 1))) s
    (isa.runBlock (decChar 1) (isa.runBlock (decChar 0) (isa.runBlock xorEax s))) :=
  ((chars_zero s).next 0).next 1

theorem three_chars (s : State) : Chars (rA2 (dchr s 0) (dchr s 1) (dchr s 2))
    (0 ||| fl (lA0 (dchr s 0)) ||| fl (lA1 (dchr s 0) (dchr s 1)) ||| fl (rA2 (dchr s 0) (dchr s 1) (dchr s 2))) s
    (isa.runBlock (decChar 2) (isa.runBlock (decChar 1) (isa.runBlock (decChar 0) (isa.runBlock xorEax s)))) :=
  (two_chars s).next 2

/-- What the code for the leftover chars does: it writes `out`, and leaves the
    error register zero only if it was zero before and `ok` holds. -/
structure RawStep (out : List Byte) (ok : Bool) (s s' : State) : Prop where
  mem : s'.mem = s.mem.write (s.r edi) out
  dx : s'.r edx = 0 ↔ s.r edx = 0 ∧ ok = true
  di : s'.r edi = s.r edi + BitVec.ofNat 32 out.length
  sp : s'.r esp = s.r esp

def twoFin : List Instr := chkLow 15 ++ [shri eax 4, stb edi 0 eax, addi edi 1]
def threeFin : List Instr :=
  chkLow 3 ++ [mov ebx eax, shri ebx 10, stb edi 0 ebx, shri eax 2, stb edi 1 eax, addi edi 2]

theorem decTwo_split : decTwo = xorEax ++ decChar 0 ++ decChar 1 ++ twoFin := by
  unfold decTwo twoFin xorEax; simp only [List.append_assoc]
theorem decThree_split : decThree = xorEax ++ decChar 0 ++ decChar 1 ++ decChar 2 ++ threeFin := by
  unfold decThree threeFin xorEax; simp only [List.append_assoc]

theorem twoFin_mem (t : State) :
    (isa.runBlock twoFin t).mem = t.mem.write (t.r edi) [(t.r eax >>> 4).extractLsb' 0 8] := by
  simp only [twoFin, chkLow]; rsimp; simp [edi, eax, ebx, edx, leBytes_one]
theorem twoFin_edx (t : State) : (isa.runBlock twoFin t).r edx = t.r edx ||| (t.r eax &&& 15) := by
  simp only [twoFin, chkLow]; rsimp; simp [edi, eax, ebx, edx]
theorem twoFin_edi (t : State) : (isa.runBlock twoFin t).r edi = t.r edi + BitVec.ofNat 32 1 := by
  simp only [twoFin, chkLow]; rsimp; simp [edi, eax, ebx, edx]

theorem threeFin_mem (t : State) : (isa.runBlock threeFin t).mem =
    t.mem.write (t.r edi) [(t.r eax >>> 10).extractLsb' 0 8, (t.r eax >>> 2).extractLsb' 0 8] := by
  rw [← write2]; simp only [threeFin, chkLow]; rsimp; simp [edi, eax, ebx, edx, leBytes_one]
theorem threeFin_edx (t : State) : (isa.runBlock threeFin t).r edx = t.r edx ||| (t.r eax &&& 3) := by
  simp only [threeFin, chkLow]; rsimp; simp [edi, eax, ebx, edx]
theorem threeFin_edi (t : State) : (isa.runBlock threeFin t).r edi = t.r edi + BitVec.ofNat 32 2 := by
  simp only [threeFin, chkLow]; rsimp; simp [edi, eax, ebx, edx]

theorem two_bits (b0 b1 : Bool) (q0 q1 : BitVec 6) :
    [(dstep (dstep 0 (cwOf b0 q0)) (cwOf b1 q1) >>> 4).extractLsb' 0 8] =
      (bytesOf (qOf b0 q0 ++ qOf b1 q1 ++ (0 : BitVec 6) ++ (0 : BitVec 6))).take 1 := by
  simp only [bytesOf, List.take, List.cons.injEq, and_true, dstep, cwOf, qOf]
  cases b0 <;> cases b1 <;> simp only [if_true, if_false, Bool.false_eq_true] <;> bv_decide

theorem three_bits (b0 b1 b2 : Bool) (q0 q1 q2 : BitVec 6) :
    let g := dstep (dstep (dstep 0 (cwOf b0 q0)) (cwOf b1 q1)) (cwOf b2 q2)
    [(g >>> 10).extractLsb' 0 8, (g >>> 2).extractLsb' 0 8] =
      (bytesOf (qOf b0 q0 ++ qOf b1 q1 ++ qOf b2 q2 ++ (0 : BitVec 6))).take 2 := by
  simp only [bytesOf, List.take, List.cons.injEq, and_true, dstep, cwOf, qOf]
  refine ⟨?_, ?_⟩ <;> cases b0 <;> cases b1 <;> cases b2 <;>
    simp only [if_true, if_false, Bool.false_eq_true] <;> bv_decide

theorem two_bytes (c0 c1 : Byte) : [(lA1 c0 c1 >>> 4).extractLsb' 0 8] = two c0 c1 := by
  simp only [lA1, lA0, cw_eq, two_bits, qOf_eq, two, quadBytes, qval_pad]
theorem three_bytes (c0 c1 c2 : Byte) :
    [(rA2 c0 c1 c2 >>> 10).extractLsb' 0 8, (rA2 c0 c1 c2 >>> 2).extractLsb' 0 8] = three c0 c1 c2 := by
  have := three_bits (qok c0) (qok c1) (qok c2) (qval c0) (qval c1) (qval c2)
  simp only [rA2, lA1, lA0, cw_eq]
  simp only [qOf_eq] at this
  rw [this, three, quadBytes, qval_pad]

theorem two_err_bits (e : BitVec 32) (b0 b1 : Bool) (q0 q1 : BitVec 6) :
    let a0 := dstep 0 (cwOf b0 q0)
    let a1 := dstep a0 (cwOf b1 q1)
    e ||| (0 ||| fl a0 ||| fl a1) ||| (a1 &&& 15) = 0 ↔
      e = 0 ∧ b0 = true ∧ b1 = true ∧ q1.extractLsb' 0 4 = 0 := by
  simp only [dstep, cwOf, fl]
  cases b0 <;> cases b1 <;> simp only [if_true, if_false, Bool.false_eq_true, true_and, false_and, and_false,
    iff_false] <;> bv_decide

theorem three_err_bits (e : BitVec 32) (b0 b1 b2 : Bool) (q0 q1 q2 : BitVec 6) :
    let a0 := dstep 0 (cwOf b0 q0)
    let a1 := dstep a0 (cwOf b1 q1)
    let a2 := dstep a1 (cwOf b2 q2)
    e ||| (0 ||| fl a0 ||| fl a1 ||| fl a2) ||| (a2 &&& 3) = 0 ↔
      e = 0 ∧ b0 = true ∧ b1 = true ∧ b2 = true ∧ q2.extractLsb' 0 2 = 0 := by
  simp only [dstep, cwOf, fl]
  cases b0 <;> cases b1 <;> cases b2 <;> simp only [if_true, if_false, Bool.false_eq_true, true_and, false_and,
    and_false, iff_false] <;> bv_decide

theorem two_of_chars {s t : State} (h : Chars (lA1 (dchr s 0) (dchr s 1))
      (0 ||| fl (lA0 (dchr s 0)) ||| fl (lA1 (dchr s 0) (dchr s 1))) s t) :
    RawStep (two (dchr s 0) (dchr s 1))
      (qok (dchr s 0) && qok (dchr s 1) && decide ((qval (dchr s 1)).extractLsb' 0 4 = 0)) s
      (isa.runBlock twoFin t) := by
  have hd := h.r edi (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [twoFin_mem, h.ax, hd, h.mem, two_bytes]
  · rw [twoFin_edx, h.dx, h.ax]
    simp only [lA1, lA0, cw_eq, two_err_bits, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  · rw [twoFin_edi, hd]; rfl
  · rw [r_block [eax, ebx, edx, edi] (is := twoFin) (by decide) t esp (by decide), h.r esp (by decide)]

theorem three_of_chars {s t : State} (h : Chars (rA2 (dchr s 0) (dchr s 1) (dchr s 2))
      (0 ||| fl (lA0 (dchr s 0)) ||| fl (lA1 (dchr s 0) (dchr s 1)) |||
        fl (rA2 (dchr s 0) (dchr s 1) (dchr s 2))) s t) :
    RawStep (three (dchr s 0) (dchr s 1) (dchr s 2))
      (qok (dchr s 0) && qok (dchr s 1) && qok (dchr s 2) && decide ((qval (dchr s 2)).extractLsb' 0 2 = 0)) s
      (isa.runBlock threeFin t) := by
  have hd := h.r edi (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [threeFin_mem, h.ax, hd, h.mem, three_bytes]
  · rw [threeFin_edx, h.dx, h.ax]
    simp only [rA2, lA1, lA0, cw_eq, three_err_bits, Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  · rw [threeFin_edi, hd]; rfl
  · rw [r_block [eax, ebx, edx, edi] (is := threeFin) (by decide) t esp (by decide), h.r esp (by decide)]

theorem two_step (s : State) : RawStep (two (dchr s 0) (dchr s 1))
    (qok (dchr s 0) && qok (dchr s 1) && decide ((qval (dchr s 1)).extractLsb' 0 4 = 0)) s
    (isa.runBlock decTwo s) := by
  rw [decTwo_split]
  repeat rw [Isa.runBlock_append]
  exact two_of_chars (two_chars s)

theorem three_step (s : State) : RawStep (three (dchr s 0) (dchr s 1) (dchr s 2))
    (qok (dchr s 0) && qok (dchr s 1) && qok (dchr s 2) && decide ((qval (dchr s 2)).extractLsb' 0 2 = 0)) s
    (isa.runBlock decThree s) := by
  rw [decThree_split]
  repeat rw [Isa.runBlock_append]
  exact three_of_chars (three_chars s)

theorem one_step (s : State) : RawStep [] false s (isa.runBlock decBad s) := by
  have hdx : (isa.runBlock decBad s).r edx = 1 := by simp only [decBad]; rsimp; simp [edx]
  exact ⟨by rw [mem_block (by decide), Mem.write_nil], by rw [hdx]; simp,
    by rw [r_block [edx] (by decide) s edi (by decide)]; simp, r_block [edx] (by decide) s esp (by decide)⟩

theorem zero_step (s : State) : RawStep [] true s (isa.runBlock [] s) :=
  ⟨by simp [Isa.runBlock, Mem.write_nil], by simp [Isa.runBlock], by simp [Isa.runBlock], rfl⟩

/-! ## Finishing -/

theorem noPads_ebx (t : State) : (isa.runBlock noPads t).r ebx = 0 := by simp only [noPads]; rsimp; simp
theorem noPads_r (t : State) (r : Reg) (hr : r ∉ [ebx]) : (isa.runBlock noPads t).r r = t.r r :=
  r_block _ (by decide) t r hr
theorem noPads_mem (t : State) : (isa.runBlock noPads t).mem = t.mem := mem_block (by decide) t

theorem raw_finish {s₀ s s' : State} {j : Nat} {W t out : List Byte} {ok : Bool} (hp : DecPre false s₀)
    (hI : DecInv 0 errD s₀ j W s) (hj : j + t.length = (s₀.r ebp).toNat) (ht : t.length < 4)
    (hr : s.mem.read (s.r esi) t.length = t) (hd : VB64.decodeRaw t = if ok then some out else none)
    (hl : out.length = t.length - 1) (hS : RawStep out ok s s') :
    FinalPre false s₀ (isa.runBlock noPads s') := by
  have hn := (s₀.r ebp).isLt
  have hm := hI.mod4
  have hcap : decCap false (s₀.r ebp).toNat = (s₀.r ebp).toNat / 4 * 3 + ((s₀.r ebp).toNat % 4 - 1) := rfl
  have hrd := dec_read hp hI (c := t.length) (by omega)
  rw [hr, List.take_of_length_le (by simp; omega)] at hrd
  have hsplit : dinp s₀ = (dinp s₀).take j ++ t := by
    conv => lhs; rw [← List.take_append_drop j (dinp s₀), ← hrd]
  have hdec := decodeRaw_split ((dinp s₀).take j) t (by simp; omega)
  rw [← hsplit, hd] at hdec
  have hdx := noPads_r s' edx (by decide)
  refine ⟨W ++ out, ?_, ?_, ?_, ?_⟩
  · rw [List.length_append, hI.wlen]; omega
  · rw [noPads_mem, hS.mem, hI.di, hI.mem, ← hI.wlen, Mem.write_append]
    rw [hI.wlen]; have := hp.dst; omega
  · rw [noPads_r _ _ (by decide), hS.sp, hI.sp]
  · rw [show dec false (dinp s₀) = VB64.decodeRaw (dinp s₀) from rfl, hdec]
    cases hall : ((dinp s₀).take j).all qok
    · simp only [if_false, Bool.false_eq_true]
      rw [hdx, ne_eq, hS.dx]
      exact fun h => hI.err.mpr hall h.1
    · simp only [if_true]
      have hok : s.r edx = 0 := Classical.byContradiction fun h => by have := hI.err.mp h; simp [hall] at this
      cases ok
      · simp only [Bool.false_eq_true, if_false, Option.map_none]
        rw [hdx, ne_eq, hS.dx]; simp
      · simp only [if_true, Option.map_some]
        refine ⟨by rw [hI.wok hall]; exact List.prefix_refl _, by rw [hdx, hS.dx]; exact ⟨hok, rfl⟩, ?_⟩
        rw [noPads_ebx, noPads_r _ _ (by decide), hS.di, hI.di, List.length_append, decodeBody_length,
          List.length_take, Nat.min_eq_left (by simp; omega), ← ofNat_add_ofNat]
        generalize BitVec.ofNat 32 (j / 4 * 3) = a
        generalize BitVec.ofNat 32 out.length = b
        generalize s₀.r edi = d
        bv_decide

theorem read3 (s : State) : s.mem.read (s.r esi) 3 = [dchr s 0, dchr s 1, dchr s 2] := by
  simp [Mem.read, List.ofFn_succ, dchr]
theorem read2 (s : State) : s.mem.read (s.r esi) 2 = [dchr s 0, dchr s 1] := by
  simp [Mem.read, List.ofFn_succ, dchr]
theorem read1 (s : State) : s.mem.read (s.r esi) 1 = [dchr s 0] := by
  simp [Mem.read, List.ofFn_succ, dchr]

theorem dec_raw_part {s₀ : State} (hp : DecPre false s₀) (s : State) (h : ∃ j W, DecInv 0 errD s₀ j W s) :
    isa.Terminates decRawPart s (FinalPre false s₀) := by
  have hn := (s₀.r ebp).isLt
  apply Isa.seq_rule _ (dec_scalar_loop rfl (by decide) hp s h)
  rintro s ⟨j, W, hI, hlt⟩
  apply Isa.seq_rule (fun u => FinalPre false s₀ (isa.runBlock noPads u)) _ (fun u h => Isa.block_rule h)
  have hle := hI.le
  have finish := fun {t out ok s'} (hj : j + t.length = (s₀.r ebp).toNat) =>
    raw_finish (t := t) (out := out) (ok := ok) (s' := s') hp hI hj
  apply Isa.ite_rule <;> intro h3 <;> rw [test_eqi (by omega) (by omega) hI.bp] at h3 <;> simp at h3
  · apply Isa.block_rule
    exact finish (t := [dchr s 0, dchr s 1, dchr s 2]) (by simp; omega) (by simp) (read3 s)
      (decodeRaw_three_eq _ _ _) (by simp [three]) (three_step s)
  apply Isa.ite_rule <;> intro h2 <;> rw [test_eqi (by omega) (by omega) hI.bp] at h2 <;> simp at h2
  · apply Isa.block_rule
    exact finish (t := [dchr s 0, dchr s 1]) (by simp; omega) (by simp) (read2 s)
      (decodeRaw_two_eq _ _) (by simp [two]) (two_step s)
  apply Isa.ite_rule <;> intro h1 <;> rw [test_eqi (by omega) (by omega) hI.bp] at h1 <;> simp at h1
  · apply Isa.block_rule
    exact finish (t := [dchr s 0]) (by simp; omega) (by simp) (read1 s) rfl rfl (one_step s)
  · apply Isa.block_rule
    exact finish (t := []) (by simp; omega) (by simp) (by simp [Mem.read]) rfl rfl (zero_step s)

/-! ## The whole functions -/

theorem decodeRawWith_eq (tbls : List (List Byte)) (setup : List Instr) (main : P) :
    decodeRawWith tbls setup main = framed tbls ([xor edx edx] ++ setup) decPost main := by
  simp [decodeRawWith, framed, decFinal, decPost, List.append_assoc]

theorem raw_edx (tbls : List (List Byte)) (setup : List Instr) (hsr : setup.all (rIn []) = true) (s : State) :
    (isa.runBlock (prologue tbls ++ ([xor edx edx] ++ setup)) s).r edx = 0 := by
  rw [Isa.runBlock_append, Isa.runBlock_append, r_block [] hsr _ _ (by simp)]
  rsimp; simp

/-- Functional correctness of the unpadded integer-only decoders,
    `vb64url_decode_i686` with the URL-safe alphabet. The contract is that of
    `decodeScalar_correct`, but the capacity is now exactly the length that
    valid input decodes to. -/
theorem decodeRawScalar_correct (s : State) (hp : DecPre32 false [] s) :
    isa.Terminates decodeRawScalar s (DecPost false [] s) := by
  rw [decodeRawScalar, decodeRawWith_eq]
  apply dec_framed false [] _ _ (by simp) (by decide) (by decide) (by decide) (by decide) s hp
  intro t hpt ht
  have h0 : t.r edx = 0 := by rw [ht]; exact raw_edx _ _ (by decide) s
  exact dec_raw_part hpt t ⟨0, [], dec_init errD (Nat.zero_le _) (by unfold errD; simp [h0])⟩

/-- Functional correctness of the unpadded SSSE3 decoders,
    `vb64url_decode_i686_ssse3` with the URL-safe alphabet. -/
theorem decodeRawSsse3_correct (s : State) (hp : DecPre32 false decTbls s) :
    isa.Terminates decodeRawSsse3 s (DecPost false decTbls s) := by
  rw [decodeRawSsse3, decodeRawWith_eq]
  apply dec_framed false decTbls _ _ (by decide_alphabet) (by decide_alphabet) (by decide_alphabet) (by decide)
    (by decide) s hp
  intro t hpt ht
  have h0 : t.r edx = 0 := by rw [ht]; exact raw_edx _ _ (by decide) s
  exact dec_sse_part rfl t hpt (dec_sse_setup _ (by decide) (by decide) s hp ht) h0 (Nat.zero_le _) (by decide)
    (dec_raw_part hpt)

end VB64.X86_32
