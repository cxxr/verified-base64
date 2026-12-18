import VB64.Effects
import VB64.X86.Safety
import VB64.X86.DecodeAvx

namespace VB64.X86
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
  | .vloadx _ b k | .vinsert _ b k => .read b k 16
  | .vstore b k _ => .write b k 32
  | .vstoreq b k _ => .write b k 8
  | .vstored2 b k _ => .write b k 4
  | .xconst _ bs | .vconst _ bs => .literal bs.length 16
  | .mov .. | .movi .. | .add .. | .sub .. | .and .. | .or .. | .xor .. | .not ..
  | .addi .. | .subi .. | .andi .. | .shli .. | .shri .. | .sari .. | .movq ..
  | .movdqa .. | .pshufb .. | .pand .. | .por .. | .pxor .. | .paddb .. | .psubb ..
  | .psubusb .. | .pcmpeqb .. | .pcmpgtb .. | .pmulhuw .. | .pmullw .. | .pmaddubsw ..
  | .pmaddwd .. | .psrld .. | .psrldq .. | .pmovmskb .. | .v256 .. | .vextract ..
  | .vzeroupper => .none

theorem footprint_leak (i : Instr) (s : State) :
    (footprint i).observations s.r 4 = leak i s := by
  cases i <;> simp [footprint, Ref.observations, leak]

/-- The same width and address used by the checker suffice for every
memory dependency and every write in the ISA semantics. -/
theorem footprint_effect (i : Instr) (s : State) :
    (footprint i).Effect s.r 4 s.mem (fun m => step i {s with mem := m})
      (fun u m => {u with mem := m}) Mem.write := by
  cases i <;> simp only [footprint, Ref.Effect] <;> try exact fun _ => rfl
  case ldb => intro m h; simp only [step, h.first]; rfl
  case loadu | vloadx | vinsert =>
    intro m h
    unfold Window at h
    simp only [step, h] <;> rfl
  case stb b k r => exact ⟨leBytes (s.r r) 1, rfl, fun _ => rfl⟩
  case storeu b k r => exact ⟨List.ofFn (s.x r), List.length_ofFn, fun _ => rfl⟩
  case storeq b k r => exact ⟨(List.ofFn (s.x r)).take 8, by simp, fun _ => rfl⟩
  case stored b k r => exact ⟨(List.ofFn (s.x r)).take 4, by simp, fun _ => rfl⟩
  case vstore b k r => exact ⟨List.ofFn (s.x r) ++ List.ofFn (s.y r), by simp, fun _ => rfl⟩
  case vstoreq b k r => exact ⟨(List.ofFn (s.x r)).take 8, by simp, fun _ => rfl⟩
  case vstored2 b k r => exact ⟨((List.ofFn (s.x r)).drop 8).take 4, by simp, fun _ => rfl⟩

def motion (i : Instr) (r : Reg) : Move :=
  if writesR i ≠ some r then .up 0 else
    match i with
    | .addi _ k => .up k
    | .subi _ k => .down k
    | _ => .unknown

theorem motion_sound (i : Instr) (s : State) (r : Reg) :
    Move.matches (s.r r) ((step i s).r r) (motion i r) := by
  unfold motion
  split
  · rename_i h; simp [Move.matches, step_r_frame i s r h]
  · rename_i h
    cases i <;> simp [writesR] at h <;> try trivial
    all_goals subst r <;> simp [step, State.setR, Move.matches]

def access : Model isa Reg 64 where
  reg := State.r
  src := rsi
  dst := rdi
  len := rdx
  sp := 4
  ref := footprint
  move := motion
  sound := motion_sound

private theorem geGuard {k : Nat} (hk : k < 2^64) (s : State)
    (h : isa.test (.geu rdx k) s = true) : k ≤ access.left s := by
  rw [test_geu hk (s.r rdx).isLt (by simp)] at h
  exact of_decide_eq_true h

private theorem eqGuard {k : Nat} (hk : k < 2^64) (s : State)
    (h : isa.test (.eqi rdx k) s = true) : access.left s = k := by
  rw [test_eqi hk (s.r rdx).isLt (by simp)] at h
  exact of_decide_eq_true h

private theorem quad (s : State) (ha : isa.test (.aligned4 rdx) s = true)
    (hz : isa.test (.eqi rdx 0) s = false) : 4 ≤ access.left s := by
  rw [test_aligned4 (s.r rdx).isLt (by simp)] at ha
  rw [test_eqi (by decide) (s.r rdx).isLt (by simp)] at hz
  change 4 ≤ (s.r rdx).toNat
  simp at ha hz
  omega

private theorem encPart (s : State) :
    access.Last (access.buffers s encoded) encoded 0 encScalarPart := by
  refine Triple.seq (access.bulk 3 3 4 (geGuard (by decide))
    (by unfold encoded; omega) (by dsimp only [Model.buffers]; decide +kernel)) ?_
  exact access.encTails 1 2 (eqGuard (by decide)) (eqGuard (by decide))
    (by dsimp only [Model.buffers]; decide +kernel) (by dsimp only [Model.buffers]; decide +kernel)

private theorem decPart (s : State) :
    access.Last (access.buffers s decoded) decoded 4 decScalarPart := by
  refine Triple.seq (access.bulk 8 4 3 (geGuard (by decide))
    (by unfold decoded; omega) (by dsimp only [Model.buffers]; decide +kernel)) ?_
  exact access.decTail 4 (by dsimp only [Model.buffers]; decide +kernel)

private theorem decodeProof (s : State) {p : P}
    (h : access.Last (access.buffers s decoded) decoded 4 p) :
    access.Last (access.buffers s decoded) decoded 0 (decodeWith p) := by
  refine Triple.seq ?_ (access.stackOnly (d := 0) (by dsimp only [Model.buffers]; decide +kernel))
  refine Triple.seq (access.setup (by dsimp only [Model.buffers]; decide +kernel)) ?_
  exact access.decGuard quad h (by dsimp only [Model.buffers]; decide +kernel)

private theorem encodeScalarProof (s : State) :
    access.Last (access.buffers s encoded) encoded 0 encodeScalar := by
  refine Triple.seq ?_ (access.stackOnly (d := 0) (by dsimp only [Model.buffers]; decide +kernel))
  refine Triple.seq (access.setup (by dsimp only [Model.buffers]; decide +kernel)) ?_
  exact encPart s

private theorem decodeScalarProof (s : State) :
    access.Last (access.buffers s decoded) decoded 0 decodeScalar := by
  apply decodeProof
  exact decPart s

theorem encodeScalar_safe {s u t} (hp : EncPre s) (e : isa.Exec encodeScalar s u t) :
    isa.Checked (access.allowed (access.buffers s encoded)) encodeScalar s u t :=
  ((encodeScalarProof s) e (access.start s encoded hp.src hp.dst)).1

theorem decodeScalar_safe {s u t} (hp : DecPre s) (e : isa.Exec decodeScalar s u t) :
    isa.Checked (access.allowed (access.buffers s decoded)) decodeScalar s u t :=
  ((decodeScalarProof s) e (access.start s decoded hp.src hp.dst)).1

private theorem encodeSsse3Proof (s : State) :
    access.Last (access.buffers s encoded) encoded 0 encodeSsse3 := by
  refine Triple.seq ?_ (access.stackOnly (d := 0) (by dsimp only [Model.buffers]; decide +kernel))
  refine Triple.seq (access.setup (by dsimp only [Model.buffers]; decide +kernel)) ?_
  refine Triple.seq (access.bulk 28 24 32 (geGuard (by decide))
    (by unfold encoded; omega) (by dsimp only [Model.buffers]; decide +kernel)) ?_
  exact encPart s

private theorem decodeSsse3Proof (s : State) :
    access.Last (access.buffers s decoded) decoded 0 decodeSsse3 := by
  apply decodeProof
  refine Triple.seq (access.setup (by dsimp only [Model.buffers]; decide +kernel)) ?_
  refine Triple.seq (access.bulk 20 16 12 (geGuard (by decide))
    (by unfold decoded; omega) (by dsimp only [Model.buffers]; decide +kernel)) ?_
  exact decPart s

theorem encodeSsse3_safe {s u t} (hp : EncPre s) (e : isa.Exec encodeSsse3 s u t) :
    isa.Checked (access.allowed (access.buffers s encoded)) encodeSsse3 s u t :=
  ((encodeSsse3Proof s) e (access.start s encoded hp.src hp.dst)).1

theorem decodeSsse3_safe {s u t} (hp : DecPre s) (e : isa.Exec decodeSsse3 s u t) :
    isa.Checked (access.allowed (access.buffers s decoded)) decodeSsse3 s u t :=
  ((decodeSsse3Proof s) e (access.start s decoded hp.src hp.dst)).1

private theorem encodeAvx2Proof (s : State) :
    access.Last (access.buffers s encoded) encoded 0 encodeAvx2 := by
  refine Triple.seq ?_ (access.stackOnly (d := 0) (by dsimp only [Model.buffers]; decide +kernel))
  refine Triple.seq (access.setup (by dsimp only [Model.buffers]; decide +kernel)) ?_
  refine Triple.seq (access.bulk 52 48 64 (geGuard (by decide))
    (by unfold encoded; omega) (by dsimp only [Model.buffers]; decide +kernel)) ?_
  refine Triple.seq (access.setup (by dsimp only [Model.buffers]; decide +kernel)) ?_
  refine Triple.seq (access.bulk 28 24 32 (geGuard (by decide))
    (by unfold encoded; omega) (by dsimp only [Model.buffers]; decide +kernel)) ?_
  exact encPart s

private theorem decodeAvx2Proof (s : State) :
    access.Last (access.buffers s decoded) decoded 0 decodeAvx2 := by
  apply decodeProof
  refine Triple.seq (access.setup (by dsimp only [Model.buffers]; decide +kernel)) ?_
  refine Triple.seq (access.bulk 36 32 24 (geGuard (by decide))
    (by unfold decoded; omega) (by dsimp only [Model.buffers]; decide +kernel)) ?_
  refine Triple.seq (access.setup (by dsimp only [Model.buffers]; decide +kernel)) ?_
  refine Triple.seq (access.bulk 20 16 12 (geGuard (by decide))
    (by unfold decoded; omega) (by dsimp only [Model.buffers]; decide +kernel)) ?_
  exact decPart s

theorem encodeAvx2_safe {s u t} (hp : EncPre s) (e : isa.Exec encodeAvx2 s u t) :
    isa.Checked (access.allowed (access.buffers s encoded)) encodeAvx2 s u t :=
  ((encodeAvx2Proof s) e (access.start s encoded hp.src hp.dst)).1

theorem decodeAvx2_safe {s u t} (hp : DecPre s) (e : isa.Exec decodeAvx2 s u t) :
    isa.Checked (access.allowed (access.buffers s decoded)) decodeAvx2 s u t :=
  ((decodeAvx2Proof s) e (access.start s decoded hp.src hp.dst)).1

/-- Additional caller obligation for the return instruction appended by the printer.
The caller supplies a readable return word outside the writable destination. -/
def ReturnSlot (s : State) (cap : Nat → Nat) : Prop :=
  (s.r 4).toNat + 8 < 2^64 ∧
    ((s.r rdi).toNat + cap (s.r rdx).toNat ≤ (s.r 4).toNat ∨
      (s.r 4).toNat + 8 ≤ (s.r rdi).toNat)

def ReturnSafe (s u : State) : Prop :=
  u.r 4 = s.r 4 ∧ (u.r 4).toNat + 8 < 2^64 ∧ u.mem.read (u.r 4) 8 = s.mem.read (s.r 4) 8

/-- Data-memory semantics of the near ret appended by the printer.
The pair holds the target word and the updated stack pointer. -/
def ret (u : State) : BitVec 64 × BitVec 64 :=
  (VB64.ofLeBytes 64 (u.mem.read (u.r 4) 8), u.r 4 + 8)

theorem ReturnSafe.ret_checked {s u : State} (h : ReturnSafe s u)
    {p : Permissions 64} (hm : (Span.mk (s.r 4).toNat 8).mapped p.read) :
    (∀ j : Fin 8, p.read (u.r 4 + BitVec.ofNat 64 j.val)) ∧
    (ret u).1 = VB64.ofLeBytes 64 (s.mem.read (s.r 4) 8) ∧
    (ret u).2.toNat = (s.r 4).toNat + 8 := by
  obtain ⟨sp, hn, word⟩ := h
  refine ⟨?_, congrArg (VB64.ofLeBytes 64) word, ?_⟩
  · intro j
    have hj := j.isLt
    have he := congrArg BitVec.toNat sp
    apply hm <;>
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show j.val < 2^64 by omega),
        Nat.mod_eq_of_lt (show (u.r 4).toNat + j.val < 2^64 by omega)] <;> omega
  · change (u.r 4 + 8).toNat = _
    rw [BitVec.toNat_add, show (8 : BitVec 64).toNat = 8 by rfl, Nat.mod_eq_of_lt hn, sp]

private theorem returnSafe {s u : State} {cap : Nat → Nat} {bs : List Byte}
    (h : ReturnSlot s cap) (hd : (s.r rdi).toNat + cap (s.r rdx).toNat < 2^64)
    (hp : preserved u = preserved s) (hm : u.mem = s.mem.write (s.r rdi) bs)
    (hl : bs.length ≤ cap (s.r rdx).toNat) : ReturnSafe s u := by
  have sp : u.r 4 = s.r 4 := congrFun hp 4
  obtain ⟨ha, hdis⟩ := h
  refine ⟨sp, by rw [sp]; exact ha, ?_⟩
  rw [sp, hm, Mem.read_write_disjoint] <;> omega

theorem encodeScalar_call_safe {s u t} (hp : EncPre s) (hs : ReturnSlot s encoded)
    (e : isa.Exec encodeScalar s u t) :
    isa.Checked (access.allowed (access.buffers s encoded)) encodeScalar s u t ∧ ReturnSafe s u := by
  refine ⟨encodeScalar_safe hp e, ?_⟩
  apply returnSafe hs hp.dst (encodeScalar_abi e) (of_terminates (encodeScalar_correct s hp) e).2
  simp [VB64.encode_length, encoded]

theorem decodeScalar_call_safe {s u t} (hp : DecPre s) (hs : ReturnSlot s decoded)
    (e : isa.Exec decodeScalar s u t) :
    isa.Checked (access.allowed (access.buffers s decoded)) decodeScalar s u t ∧ ReturnSafe s u := by
  refine ⟨decodeScalar_safe hp e, ?_⟩
  obtain ⟨_, hl, hm, _⟩ := of_terminates (decodeScalar_correct s hp) e
  exact returnSafe hs hp.dst (decodeScalar_abi e) hm hl

theorem encodeSsse3_call_safe {s u t} (hp : EncPre s) (hs : ReturnSlot s encoded)
    (e : isa.Exec encodeSsse3 s u t) :
    isa.Checked (access.allowed (access.buffers s encoded)) encodeSsse3 s u t ∧ ReturnSafe s u := by
  refine ⟨encodeSsse3_safe hp e, ?_⟩
  apply returnSafe hs hp.dst (encodeSsse3_abi e) (of_terminates (encodeSsse3_correct s hp) e).2
  simp [VB64.encode_length, encoded]

theorem decodeSsse3_call_safe {s u t} (hp : DecPre s) (hs : ReturnSlot s decoded)
    (e : isa.Exec decodeSsse3 s u t) :
    isa.Checked (access.allowed (access.buffers s decoded)) decodeSsse3 s u t ∧ ReturnSafe s u := by
  refine ⟨decodeSsse3_safe hp e, ?_⟩
  obtain ⟨_, hl, hm, _⟩ := of_terminates (decodeSsse3_correct s hp) e
  exact returnSafe hs hp.dst (decodeSsse3_abi e) hm hl

theorem encodeAvx2_call_safe {s u t} (hp : EncPre s) (hs : ReturnSlot s encoded)
    (e : isa.Exec encodeAvx2 s u t) :
    isa.Checked (access.allowed (access.buffers s encoded)) encodeAvx2 s u t ∧ ReturnSafe s u := by
  refine ⟨encodeAvx2_safe hp e, ?_⟩
  apply returnSafe hs hp.dst (encodeAvx2_abi e) (of_terminates (encodeAvx2_correct s hp) e).2
  simp [VB64.encode_length, encoded]

theorem decodeAvx2_call_safe {s u t} (hp : DecPre s) (hs : ReturnSlot s decoded)
    (e : isa.Exec decodeAvx2 s u t) :
    isa.Checked (access.allowed (access.buffers s decoded)) decodeAvx2 s u t ∧ ReturnSafe s u := by
  refine ⟨decodeAvx2_safe hp e, ?_⟩
  obtain ⟨_, hl, hm, _⟩ := of_terminates (decodeAvx2_correct s hp) e
  exact returnSafe hs hp.dst (decodeAvx2_abi e) hm hl

end VB64.X86
