import VB64.Effects
import VB64.Wasm.DecodeMain

/-! # WebAssembly: every access stays inside the caller's buffers

An access past the end of linear memory would trap. One inside it but outside
the buffers would silently read or overwrite other data in the module. -/

namespace VB64.Wasm
open Access VB64.Isa

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def footprint : Instr → Ref Reg
  | .ldb _ b k => .read b k 1
  | .ld32 _ b k => .read b k 4
  | .stb b k _ => .write b k 1
  | .st16 b k _ => .write b k 2
  | .st32 b k _ => .write b k 4
  | .vload _ b k => .read b k 16
  | .vstore b k _ => .write b k 16
  | .vstore64 b k _ => .write b k 8
  | .vstore32 b k _ => .write b k 4
  | .vconst _ bs => .literal bs.length 16
  | .mov .. | .movi .. | .addi .. | .subi .. | .andi .. | .ori .. | .add .. | .sub .. | .and .. | .or ..
  | .shli .. | .shri .. | .eqi .. | .nez .. | .swizzle .. | .vand .. | .vor .. | .vadd .. | .vsubs ..
  | .veq .. | .vlt .. | .vshr .. | .wshl .. | .wshr .. | .vins .. | .vext .. | .vany .. => .none

/-- There is no stack. Local 15 is never an address, so it stands in for one. -/
theorem footprint_leak (i : Instr) (s : State) : (footprint i).observations s.r 15 = leak i s := by
  cases i <;> simp [footprint, Ref.observations, leak, ea]

/-- The same width and address used by the checker suffice for every
memory dependency and every write in the ISA semantics. -/
theorem footprint_effect (i : Instr) (s : State) :
    (footprint i).Effect s.r 15 s.mem (fun m => step i {s with mem := m})
      (fun u m => {u with mem := m}) Arm32.Mem32.write := by
  cases i <;> simp only [footprint, Ref.Effect] <;> try exact fun _ => rfl
  case ldb => intro m h; simp only [step, ea, h.first]; rfl
  case ld32 =>
    intro m h
    have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    simp only [show ((0 : Fin 4).val) = 0 from rfl, show ((1 : Fin 4).val) = 1 from rfl,
      show ((2 : Fin 4).val) = 2 from rfl, show ((3 : Fin 4).val) = 3 from rfl,
      show ∀ a : BitVec 32, a + BitVec.ofNat 32 0 = a from fun a => by simp] at h0 h1 h2 h3
    simp only [step, ea]
    rw [show (3 : BitVec 32) = BitVec.ofNat 32 3 from rfl, show (2 : BitVec 32) = BitVec.ofNat 32 2 from rfl,
      show (1 : BitVec 32) = BitVec.ofNat 32 1 from rfl, h0, h1, h2, h3]
    rfl
  case vload d b k =>
    intro m h
    have : loadV m (ea s b k) = loadV s.mem (ea s b k) := funext fun i => h i
    show { s with mem := m }.setV d (loadV m (ea s b k)) = _
    rw [this]; rfl
  case stb b k r => exact ⟨le (s.r r) 1, by simp [le], fun _ => rfl⟩
  case st16 b k r => exact ⟨le (s.r r) 2, by simp [le], fun _ => rfl⟩
  case st32 b k r => exact ⟨le (s.r r) 4, by simp [le], fun _ => rfl⟩
  case vstore b k r => exact ⟨List.ofFn (s.v r), List.length_ofFn, fun _ => rfl⟩
  case vstore64 b k r => exact ⟨(List.ofFn (s.v r)).take 8, by simp, fun _ => rfl⟩
  case vstore32 b k r => exact ⟨((List.ofFn (s.v r)).drop 8).take 4, by simp, fun _ => rfl⟩

def motion (i : Instr) (r : Reg) : Move :=
  if writesR i ≠ some r then .up 0 else
    match i with
    | .addi d n k => if d = n then .up k else .unknown
    | .subi d n k => if d = n then .down k else .unknown
    | _ => .unknown

theorem motion_sound (i : Instr) (s : State) (r : Reg) :
    Move.matches (s.r r) ((step i s).r r) (motion i r) := by
  unfold motion
  split
  · rename_i h; simp [Move.matches, step_r_frame i s r h]
  · rename_i h
    cases i <;> simp [writesR] at h <;> try trivial
    all_goals subst r <;> simp [step, State.setR, Move.matches]
    all_goals rename_i d n imm; by_cases e : d = n <;> simp [e]

def access : Model isa Reg 32 where
  reg := State.r
  src := 1
  dst := 0
  len := 2
  sp := 15
  ref := footprint
  move := motion
  sound := motion_sound

private theorem geGuard {k : Nat} (hk : k < 2^32) (s : State)
    (h : isa.test (.geu 2 k) s = true) : k ≤ access.left s := by
  rw [test_geu hk (s.r 2).isLt (by simp)] at h
  exact of_decide_eq_true h

private theorem eqGuard {k : Nat} (hk : k < 2^32) (s : State)
    (h : isa.test (.eqi 2 k) s = true) : access.left s = k := by
  rw [test_eqi hk (s.r 2).isLt (by simp)] at h
  exact of_decide_eq_true h

private theorem quad (s : State) (ha : isa.test (.aligned4 2) s = true)
    (hz : isa.test (.eqi 2 0) s = false) : 4 ≤ access.left s := by
  rw [test_aligned4 (s.r 2).isLt (by simp)] at ha
  rw [test_eqi (by decide) (s.r 2).isLt (by simp)] at hz
  change 4 ≤ (s.r 2).toNat
  simp at ha hz
  omega

section
variable [Alphabet]

private theorem encodeProof (pad : Bool) (s : State) :
    access.Last (access.buffers s (encCap pad)) (encCap pad) 0 (encodeWith pad) := by
  refine Triple.seq ?_ (access.stackOnly (d := 0) (by verify))
  refine Triple.seq (access.setup (by verify)) ?_
  refine Triple.seq (access.bulk 16 12 16 (geGuard (by decide)) (by cases pad <;> caps) (by verify)) ?_
  refine Triple.seq (access.bulk 3 3 4 (geGuard (by decide)) (by cases pad <;> caps) (by verify)) ?_
  exact access.encTails pad 1 2 (eqGuard (by decide)) (eqGuard (by decide))
    (by cases pad <;> verify) (by cases pad <;> verify)

private theorem decodeProof (s : State) :
    access.Last (access.buffers s (decCap true)) (decCap true) 0 decode := by
  refine Triple.seq ?_ (access.stackOnly (d := 0) (by verify))
  refine Triple.seq (access.setup (by verify)) ?_
  refine access.decGuard quad ?_ (by verify)
  refine Triple.seq (access.setup (by verify)) ?_
  refine Triple.seq (access.bulk 20 16 12 (geGuard (by decide)) (by caps) (by verify)) ?_
  refine Triple.seq (access.bulk 8 4 3 (geGuard (by decide)) (by caps) (by verify)) ?_
  exact access.decTail 4 (by verify)

private theorem decodeRawProof (s : State) :
    access.Last (access.buffers s (decCap false)) (decCap false) 0 decodeRaw := by
  refine Triple.seq ?_ (access.stackOnly (d := 0) (by verify))
  refine Triple.seq (access.setup (by verify)) ?_
  refine Triple.seq (access.setup (by verify)) ?_
  refine Triple.seq (access.bulk 16 16 12 (geGuard (by decide)) (by caps) (by verify)) ?_
  refine Triple.seq (access.bulk 4 4 3 (geGuard (by decide)) (by caps) (by verify)) ?_
  exact access.decRawTails 3 2 (eqGuard (by decide)) (eqGuard (by decide)) (by verify) (by verify) (by verify)

theorem encode_safe {s u t} (hp : EncPre true s) (e : isa.Exec encode s u t) :
    isa.Checked (access.allowed (access.buffers s (encCap true))) encode s u t :=
  ((encodeProof true s) e (access.start s _ hp.src hp.dst)).1

theorem encodeRaw_safe {s u t} (hp : EncPre false s) (e : isa.Exec encodeRaw s u t) :
    isa.Checked (access.allowed (access.buffers s (encCap false))) encodeRaw s u t :=
  ((encodeProof false s) e (access.start s _ hp.src hp.dst)).1

theorem decode_safe {s u t} (hp : DecPre true s) (e : isa.Exec decode s u t) :
    isa.Checked (access.allowed (access.buffers s (decCap true))) decode s u t :=
  ((decodeProof s) e (access.start s _ hp.src hp.dst)).1

theorem decodeRaw_safe {s u t} (hp : DecPre false s) (e : isa.Exec decodeRaw s u t) :
    isa.Checked (access.allowed (access.buffers s (decCap false))) decodeRaw s u t :=
  ((decodeRawProof s) e (access.start s _ hp.src hp.dst)).1

end

end VB64.Wasm
