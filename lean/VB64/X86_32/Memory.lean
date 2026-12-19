import VB64.Effects
import VB64.X86_32.Safety
import VB64.X86_32.Abi

namespace VB64.X86_32
open Access VB64.Isa

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Complete data footprint before writeback, including unused vector lanes. -/
def footprint : Instr → Ref Reg
  | .ldb _ b k => .read b k 1
  | .stb b k _ => .write b k 1
  | .loadu _ b k => .read b k 16
  | .storeu b k _ => .write b k 16
  | .storeq b k _ => .write b k 8
  | .stored b k _ => .write b k 4
  | .ld32 _ b k => .read b k 4
  | .push _ | .pushi _ => .push 4
  | .pop _ => .read esp 0 4
  | .mov .. | .movi .. | .add .. | .sub .. | .and .. | .or .. | .xor .. | .not ..
  | .neg .. | .addi .. | .subi .. | .andi .. | .shli .. | .shri .. | .sari ..
  | .movdqa .. | .pshufb .. | .pand .. | .por .. | .pxor .. | .paddb .. | .psubusb ..
  | .pcmpeqb .. | .pcmpgtb .. | .pmulhuw .. | .pmullw .. | .pmaddubsw .. | .pmaddwd ..
  | .psrld .. | .psrldq .. | .pmovmskb .. => .none

theorem footprint_leak (i : Instr) (s : State) :
    (footprint i).observations s.r esp = leak i s := by
  cases i <;> simp [footprint, Ref.observations, leak, obsA, ea]

private theorem window32 {m m' : Mem} {base : BitVec 32} (h : Window m m' base 4) :
    rd32 m' base = rd32 m base := by
  unfold rd32
  have eq (j : Fin 4) := h j
  rw [show m' (base + 3) = m (base + 3) from eq 3,
      show m' (base + 2) = m (base + 2) from eq 2,
      show m' (base + 1) = m (base + 1) from eq 1, h.first]

/-- The same width and address used by the checker suffice for every
memory dependency and every write in the ISA semantics. -/
theorem footprint_effect (i : Instr) (s : State) :
    (footprint i).Effect s.r esp s.mem (fun m => step i {s with mem := m})
      (fun u m => {u with mem := m}) Mem.write := by
  cases i <;> simp only [footprint, Ref.Effect] <;> try exact fun _ => rfl
  case ldb => intro m h; simp only [step, ea, h.first]; rfl
  case loadu =>
    intro m h
    unfold Window at h
    simp only [step, ea, h] <;> rfl
  case stb b k r => exact ⟨leBytes (s.r r) 1, rfl, fun _ => rfl⟩
  case storeu b k r => exact ⟨List.ofFn (s.x r), List.length_ofFn, fun _ => rfl⟩
  case storeq b k r => exact ⟨(List.ofFn (s.x r)).take 8, by simp, fun _ => rfl⟩
  case stored b k r => exact ⟨(List.ofFn (s.x r)).take 4, by simp, fun _ => rfl⟩
  case ld32 => intro m h; simp only [step, ea, window32 h]; rfl
  case pop =>
    intro m h
    simp only [BitVec.add_zero] at h
    simp only [step, window32 h]; rfl
  case push r => exact ⟨leBytes (s.r r) 4, rfl, fun _ => rfl⟩
  case pushi v => exact ⟨leBytes v 4, rfl, fun _ => rfl⟩

def motion (i : Instr) (r : Reg) : Move :=
  if r ∉ writesR i then .up 0 else
    match i with
    | .addi _ k => .up k
    | .subi _ k => .down k
    | .push .. | .pushi .. => .down 4
    | .pop d => if r = esp ∧ d ≠ esp then .up 4 else .unknown
    | _ => .unknown

theorem motion_sound (i : Instr) (s : State) (r : Reg) :
    Move.matches (s.r r) ((step i s).r r) (motion i r) := by
  unfold motion
  split
  · rename_i h; simp [Move.matches, step_r_frame i s r h]
  · rename_i h
    cases i <;> simp [writesR] at h <;> try trivial
    case pop d =>
      by_cases hh : r = esp ∧ d ≠ esp
      · simp [hh, step, State.setR, Move.matches, Ne.symm hh.2]
      · simp [hh, Move.matches]
    all_goals subst r <;> simp [step, State.setR, Move.matches]

def access : Model isa Reg 32 where
  reg := State.r
  src := esi
  dst := edi
  len := ebp
  sp := esp
  ref := footprint
  move := motion
  sound := motion_sound

private theorem geGuard {k : Nat} (hk : k < 2^32) (s : State)
    (h : isa.test (.geu ebp k) s = true) : k ≤ access.left s := by
  rw [test_geu hk (s.r ebp).isLt (by simp)] at h
  exact of_decide_eq_true h

private theorem eqGuard {k : Nat} (hk : k < 2^32) (s : State)
    (h : isa.test (.eqi ebp k) s = true) : access.left s = k := by
  rw [test_eqi hk (s.r ebp).isLt (by simp)] at h
  exact of_decide_eq_true h

private theorem quad (s : State) (ha : isa.test (.aligned4 ebp) s = true)
    (hz : isa.test (.eqi ebp 0) s = false) : 4 ≤ access.left s := by
  rw [test_aligned4 (s.r ebp).isLt (by simp)] at ha
  rw [test_eqi (by decide) (s.r ebp).isLt (by simp)] at hz
  change 4 ≤ (s.r ebp).toNat
  simp at ha hz
  omega

/-- The incoming stack pointer addresses the return word, followed by three
arguments. Only the frame strictly below it is writable. -/
def bounds (s : State) (tbls : List (List Byte)) (cap : Nat → Nat) : Bounds :=
  { input := ⟨(arg s 1).toNat, (arg s 2).toNat⟩
    output := ⟨(arg s 0).toNat, cap (arg s 2).toNat⟩
    top := (s.r esp).toNat
    frame := frameSize tbls
    args := 16 }

private theorem enter (s : State) (tbls : List (List Byte)) (cap : Nat → Nat)
    (extra : List Instr) (hk : StackOk tbls s)
    (hs : (arg s 1).toNat + (arg s 2).toNat < 2^32)
    (hd : (arg s 0).toNat + cap (arg s 2).toNat < 2^32)
    (hw : extra.all (rIn [eax, ecx, edx, ebx]) = true)
    (hpush : (tbls.reverse.flatMap pushTbl).all (rIn [esp]) = true)
    (ok : access.verify (frameSize tbls) 16 false ⟨0,0,0,frameSize tbls⟩ ⟨0,0,0,0⟩
      (prologue tbls ++ extra) = true) :
    isa.Triple (access.allowed (bounds s tbls cap)) (· = s)
      (.block (prologue tbls ++ extra)) (access.Inv (bounds s tbls cap) cap 0) := by
  apply Triple.block
  intro a0 he
  subst a0
  have start : access.Holds (bounds s tbls cap) false 0 0 0 ⟨0,0,0,0⟩ s :=
    ⟨⟨rfl, Nat.zero_le _, hk.lo, hk.hi⟩, by simp⟩
  obtain ⟨a, stack, _⟩ := access.verify_sound ok s start
  obtain ⟨dst, src, len⟩ := prologue_args tbls extra hw hpush s
  refine ⟨a, stack, Nat.zero_le _, ?_⟩
  generalize isa.runBlock (prologue tbls ++ extra) s = u at dst src len ⊢
  change (bounds s tbls cap).input.fits 32 (u.r esi).toNat (u.r ebp).toNat ∧
    (bounds s tbls cap).output.fits 32 (u.r edi).toNat (cap (u.r ebp).toNat) ∧
    (u.r ebp).toNat = (u.r ebp).toNat
  rw [dst, src, len]
  exact ⟨⟨Nat.le_refl _, Nat.le_refl _, hs⟩, ⟨Nat.le_refl _, Nat.le_refl _, hd⟩, rfl⟩

def ReturnSafe (s u : State) : Prop :=
  u.r esp = s.r esp ∧ (u.r esp).toNat + 4 < 2^32 ∧
  u.mem.read (u.r esp) 4 = s.mem.read (s.r esp) 4

/-- Data-memory semantics of the near ret appended by the printer.
The pair holds the target word and the updated stack pointer. -/
def ret (u : State) : BitVec 32 × BitVec 32 :=
  (VB64.ofLeBytes 32 (u.mem.read (u.r esp) 4), u.r esp + 4)

theorem ReturnSafe.ret_checked {s u : State} (h : ReturnSafe s u)
    {p : Permissions 32} {tbls cap} (hk : StackOk tbls s) (hm : Mapped (bounds s tbls cap) p) :
    (∀ j : Fin 4, p.read (u.r esp + BitVec.ofNat 32 j.val)) ∧
    (ret u).1 = VB64.ofLeBytes 32 (s.mem.read (s.r esp) 4) ∧
    (ret u).2.toNat = (s.r esp).toNat + 4 := by
  obtain ⟨sp, hn, word⟩ := h
  refine ⟨?_, congrArg (VB64.ofLeBytes 32) word, ?_⟩
  · intro j
    have hj := j.isLt
    have he := congrArg BitVec.toNat sp
    have := hk.lo
    apply hm.stackRead <;>
      simp only [bounds, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show j.val < 2^32 by omega),
        Nat.mod_eq_of_lt (show (u.r esp).toNat + j.val < 2^32 by omega)] <;> omega
  · change (u.r esp + 4).toNat = _
    rw [BitVec.toNat_add, show (4 : BitVec 32).toNat = 4 by rfl, Nat.mod_eq_of_lt hn, sp]

private theorem returnSafe {s u : State} {tbls : List (List Byte)} {n : Nat}
    {bs junk : List Byte} (hk : StackOk tbls s) (hd : (arg s 0).toNat + n < 2^32)
    (hf : Disj (arg s 0) n (s.r esp - BitVec.ofNat 32 (frameSize tbls)) (frameSize tbls + 16))
    (hp : preserved u = preserved s) (hj : junk.length = frameSize tbls)
    (hm : u.mem = (s.mem.write (s.r esp - BitVec.ofNat 32 (frameSize tbls)) junk).write (arg s 0) bs)
    (hl : bs.length ≤ n) : ReturnSafe s u := by
  have sp : u.r esp = s.r esp := congrFun hp esp
  have := hk.hi
  have := hk.lo
  have := sp_lo_toNat tbls s hk
  unfold Disj at hf
  refine ⟨sp, by rw [sp]; omega, ?_⟩
  rw [sp, hm, Mem.read_write_disjoint, Mem.read_write_disjoint] <;> omega

section
variable [Alphabet]

/-- Run the block verifier for either alphabet. -/
local macro "verify32" : tactic => `(tactic|
  ((try dsimp only [bounds]); cases ‹Alphabet› <;> decide +kernel))

private theorem encodeScalarProof (pad : Bool) (s : State) (hp : EncPre32 pad [] s) :
    isa.Triple (access.allowed (bounds s [] (encCap pad))) (· = s) (encodeScalarWith pad)
      (access.Stack (bounds s [] (encCap pad)) 0) := by
  refine Triple.seq (enter s [] (encCap pad) [] hp.stack hp.src hp.dst (by decide) (by decide) (by verify32)) ?_
  refine Triple.seq ?_ (access.stackOnly (d := frameSize []) (by verify32))
  refine Triple.seq (access.bulk 3 3 4 (geGuard (by decide)) (by cases pad <;> caps) (by verify32)) ?_
  exact access.encTails pad 1 2 (eqGuard (by decide)) (eqGuard (by decide))
    (by cases pad <;> verify32) (by cases pad <;> verify32)

private theorem encodeSsse3Proof (pad : Bool) (s : State) (hp : EncPre32 pad encTbls s) :
    isa.Triple (access.allowed (bounds s encTbls (encCap pad))) (· = s) (encodeSsse3With pad)
      (access.Stack (bounds s encTbls (encCap pad)) 0) := by
  refine Triple.seq (enter s encTbls (encCap pad) [] hp.stack hp.src hp.dst (by decide) (by decide_alphabet)
    (by verify32)) ?_
  refine Triple.seq ?_ (access.stackOnly (d := frameSize encTbls) (by verify32))
  refine Triple.seq (access.setup (by verify32)) ?_
  refine Triple.seq (access.bulk 16 12 16 (geGuard (by decide)) (by cases pad <;> caps) (by verify32)) ?_
  refine Triple.seq (access.bulk 3 3 4 (geGuard (by decide)) (by cases pad <;> caps) (by verify32)) ?_
  exact access.encTails pad 1 2 (eqGuard (by decide)) (eqGuard (by decide))
    (by cases pad <;> verify32) (by cases pad <;> verify32)

private theorem decodeScalarProof (s : State) (hp : DecPre32 true [] s) :
    isa.Triple (access.allowed (bounds s [] (decCap true))) (· = s) decodeScalar
      (access.Stack (bounds s [] (decCap true)) 0) := by
  refine Triple.seq (enter s [] (decCap true) ([.xor edx edx, .xor ebx ebx] ++ []) hp.stack hp.src hp.dst
    (by decide) (by decide) (by verify32)) ?_
  refine Triple.seq ?_ (access.stackOnly (d := frameSize []) (by verify32))
  refine access.decGuard quad ?_ (by verify32)
  refine Triple.seq (access.bulk 8 4 3 (geGuard (by decide)) (by caps) (by verify32)) ?_
  exact access.decTail 4 (by verify32)

private theorem decodeSsse3Proof (s : State) (hp : DecPre32 true decTbls s) :
    isa.Triple (access.allowed (bounds s decTbls (decCap true))) (· = s) decodeSsse3
      (access.Stack (bounds s decTbls (decCap true)) 0) := by
  refine Triple.seq (enter s decTbls (decCap true) ([.xor edx edx, .xor ebx ebx] ++ decResident) hp.stack hp.src
    hp.dst (by decide) (by decide_alphabet) (by verify32)) ?_
  refine Triple.seq ?_ (access.stackOnly (d := frameSize decTbls) (by verify32))
  refine access.decGuard quad ?_ (by verify32)
  refine Triple.seq (access.bulk 20 16 12 (geGuard (by decide)) (by caps) (by verify32)) ?_
  refine Triple.seq (access.setup (by verify32)) ?_
  refine Triple.seq (access.bulk 8 4 3 (geGuard (by decide)) (by caps) (by verify32)) ?_
  exact access.decTail 4 (by verify32)

private theorem decodeRawScalarProof (s : State) (hp : DecPre32 false [] s) :
    isa.Triple (access.allowed (bounds s [] (decCap false))) (· = s) decodeRawScalar
      (access.Stack (bounds s [] (decCap false)) 0) := by
  refine Triple.seq (enter s [] (decCap false) ([.xor edx edx] ++ []) hp.stack hp.src hp.dst
    (by decide) (by decide) (by verify32)) ?_
  refine Triple.seq ?_ (access.stackOnly (d := frameSize []) (by verify32))
  refine Triple.seq (access.bulk 4 4 3 (geGuard (by decide)) (by caps) (by verify32)) ?_
  refine Triple.seq ?_ (access.stackOnly (d := frameSize []) (by verify32))
  exact access.decRawTails 3 2 (eqGuard (by decide)) (eqGuard (by decide)) (by verify32) (by verify32) (by verify32)

private theorem decodeRawSsse3Proof (s : State) (hp : DecPre32 false decTbls s) :
    isa.Triple (access.allowed (bounds s decTbls (decCap false))) (· = s) decodeRawSsse3
      (access.Stack (bounds s decTbls (decCap false)) 0) := by
  refine Triple.seq (enter s decTbls (decCap false) ([.xor edx edx] ++ decResident) hp.stack hp.src hp.dst
    (by decide) (by decide_alphabet) (by verify32)) ?_
  refine Triple.seq ?_ (access.stackOnly (d := frameSize decTbls) (by verify32))
  refine Triple.seq (access.bulk 16 16 12 (geGuard (by decide)) (by caps) (by verify32)) ?_
  refine Triple.seq (access.setup (by verify32)) ?_
  refine Triple.seq (access.bulk 4 4 3 (geGuard (by decide)) (by caps) (by verify32)) ?_
  refine Triple.seq ?_ (access.stackOnly (d := frameSize decTbls) (by verify32))
  exact access.decRawTails 3 2 (eqGuard (by decide)) (eqGuard (by decide)) (by verify32) (by verify32) (by verify32)

private theorem encode_return {pad : Bool} {tbls : List (List Byte)} {s u : State} (hp : EncPre32 pad tbls s)
    (h : EncPost pad tbls s u) : ReturnSafe s u := by
  obtain ⟨_, ⟨_, hj, hm⟩, h⟩ := h
  apply returnSafe hp.stack hp.dst hp.fdst h hj hm
  simp [enc_length]

private theorem decode_return {pad : Bool} {tbls : List (List Byte)} {s u : State} (hp : DecPre32 pad tbls s)
    (h : DecPost pad tbls s u) : ReturnSafe s u := by
  obtain ⟨⟨_, hl, ⟨_, hj, hm⟩, _⟩, h⟩ := h
  exact returnSafe hp.stack hp.dst hp.fdst h hj hm hl

theorem encodeScalar_safe {s u t} (hp : EncPre32 true [] s) (e : isa.Exec encodeScalar s u t) :
    isa.Checked (access.allowed (bounds s [] (encCap true))) encodeScalar s u t :=
  (encodeScalarProof true s hp e rfl).1

theorem encodeScalar_call_safe {s u t} (hp : EncPre32 true [] s) (e : isa.Exec encodeScalar s u t) :
    isa.Checked (access.allowed (bounds s [] (encCap true))) encodeScalar s u t ∧ ReturnSafe s u :=
  ⟨encodeScalar_safe hp e, encode_return hp (of_terminates (encodeScalar_correct s hp) e)⟩

theorem encodeRawScalar_safe {s u t} (hp : EncPre32 false [] s) (e : isa.Exec encodeRawScalar s u t) :
    isa.Checked (access.allowed (bounds s [] (encCap false))) encodeRawScalar s u t :=
  (encodeScalarProof false s hp e rfl).1

theorem encodeRawScalar_call_safe {s u t} (hp : EncPre32 false [] s) (e : isa.Exec encodeRawScalar s u t) :
    isa.Checked (access.allowed (bounds s [] (encCap false))) encodeRawScalar s u t ∧ ReturnSafe s u :=
  ⟨encodeRawScalar_safe hp e, encode_return hp (of_terminates (encodeRawScalar_correct s hp) e)⟩

theorem encodeSsse3_safe {s u t} (hp : EncPre32 true encTbls s) (e : isa.Exec encodeSsse3 s u t) :
    isa.Checked (access.allowed (bounds s encTbls (encCap true))) encodeSsse3 s u t :=
  (encodeSsse3Proof true s hp e rfl).1

theorem encodeSsse3_call_safe {s u t} (hp : EncPre32 true encTbls s) (e : isa.Exec encodeSsse3 s u t) :
    isa.Checked (access.allowed (bounds s encTbls (encCap true))) encodeSsse3 s u t ∧ ReturnSafe s u :=
  ⟨encodeSsse3_safe hp e, encode_return hp (of_terminates (encodeSsse3_correct s hp) e)⟩

theorem encodeRawSsse3_safe {s u t} (hp : EncPre32 false encTbls s) (e : isa.Exec encodeRawSsse3 s u t) :
    isa.Checked (access.allowed (bounds s encTbls (encCap false))) encodeRawSsse3 s u t :=
  (encodeSsse3Proof false s hp e rfl).1

theorem encodeRawSsse3_call_safe {s u t} (hp : EncPre32 false encTbls s) (e : isa.Exec encodeRawSsse3 s u t) :
    isa.Checked (access.allowed (bounds s encTbls (encCap false))) encodeRawSsse3 s u t ∧ ReturnSafe s u :=
  ⟨encodeRawSsse3_safe hp e, encode_return hp (of_terminates (encodeRawSsse3_correct s hp) e)⟩

theorem decodeScalar_safe {s u t} (hp : DecPre32 true [] s) (e : isa.Exec decodeScalar s u t) :
    isa.Checked (access.allowed (bounds s [] (decCap true))) decodeScalar s u t :=
  (decodeScalarProof s hp e rfl).1

theorem decodeScalar_call_safe {s u t} (hp : DecPre32 true [] s) (e : isa.Exec decodeScalar s u t) :
    isa.Checked (access.allowed (bounds s [] (decCap true))) decodeScalar s u t ∧ ReturnSafe s u :=
  ⟨decodeScalar_safe hp e, decode_return hp (of_terminates (decodeScalar_correct s hp) e)⟩

theorem decodeRawScalar_safe {s u t} (hp : DecPre32 false [] s) (e : isa.Exec decodeRawScalar s u t) :
    isa.Checked (access.allowed (bounds s [] (decCap false))) decodeRawScalar s u t :=
  (decodeRawScalarProof s hp e rfl).1

theorem decodeRawScalar_call_safe {s u t} (hp : DecPre32 false [] s) (e : isa.Exec decodeRawScalar s u t) :
    isa.Checked (access.allowed (bounds s [] (decCap false))) decodeRawScalar s u t ∧ ReturnSafe s u :=
  ⟨decodeRawScalar_safe hp e, decode_return hp (of_terminates (decodeRawScalar_correct s hp) e)⟩

theorem decodeSsse3_safe {s u t} (hp : DecPre32 true decTbls s) (e : isa.Exec decodeSsse3 s u t) :
    isa.Checked (access.allowed (bounds s decTbls (decCap true))) decodeSsse3 s u t :=
  (decodeSsse3Proof s hp e rfl).1

theorem decodeSsse3_call_safe {s u t} (hp : DecPre32 true decTbls s) (e : isa.Exec decodeSsse3 s u t) :
    isa.Checked (access.allowed (bounds s decTbls (decCap true))) decodeSsse3 s u t ∧ ReturnSafe s u :=
  ⟨decodeSsse3_safe hp e, decode_return hp (of_terminates (decodeSsse3_correct s hp) e)⟩

theorem decodeRawSsse3_safe {s u t} (hp : DecPre32 false decTbls s) (e : isa.Exec decodeRawSsse3 s u t) :
    isa.Checked (access.allowed (bounds s decTbls (decCap false))) decodeRawSsse3 s u t :=
  (decodeRawSsse3Proof s hp e rfl).1

theorem decodeRawSsse3_call_safe {s u t} (hp : DecPre32 false decTbls s) (e : isa.Exec decodeRawSsse3 s u t) :
    isa.Checked (access.allowed (bounds s decTbls (decCap false))) decodeRawSsse3 s u t ∧ ReturnSafe s u :=
  ⟨decodeRawSsse3_safe hp e, decode_return hp (of_terminates (decodeRawSsse3_correct s hp) e)⟩

end

end VB64.X86_32
