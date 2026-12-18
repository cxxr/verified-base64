import VB64.Effects
import VB64.Arm32.Safety
import VB64.Arm32.EncodeMain
import VB64.Arm32.DecodeMain

namespace VB64.Arm32
open Access VB64.Isa

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Complete data footprint before writeback, including unused vector lanes. -/
def footprint : Instr → Ref CReg
  | .vld k _ n => .read n 0 (8*k)
  | .vst k _ n => .write n 0 (8*k)
  | .vldl k _ n => .read n 0 k
  | .vstl k _ n => .write n 0 k
  | .vtable _ k bs => .literal bs.length (8*k)
  | .addi .. | .subi .. | .rsbi .. | .add .. | .sub .. | .orr .. | .asri .. | .vmovi ..
  | .vshr .. | .vshl .. | .vand .. | .vorr .. | .vbic .. | .vsub .. | .vceq .. | .vtst ..
  | .vtbl4 .. | .vtbx4 .. | .vmovs .. | .vmovrr .. => .none

theorem footprint_leak (i : Instr) (s : State) :
    (footprint i).observations s.r 13 = leak i s := by
  cases i <;> simp [footprint, Ref.observations, leak]

private theorem set_mem (s : State) (m : Mem32) (t : DReg) (vs : List D) :
    State.setDs {s with mem := m} t vs = { State.setDs s t vs with mem := m } := by
  induction vs generalizing s t with
  | nil => rfl
  | cons v vs ih => exact ih (s.setD t v) _

private theorem deinterleave {m m' : Mem32} {base : BitVec 32} {k}
    (h : Window m m' base (8*k)) (j : Fin k) (i : Fin 8) :
    m' (base + BitVec.ofNat 32 (k*i.val+j.val)) = m (base + BitVec.ofNat 32 (k*i.val+j.val)) := by
  have hl := Nat.mul_le_mul_left k (show i.val+1 ≤ 8 from i.isLt)
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm k 8] at hl
  exact h ⟨_, by omega⟩

/-- The same width and address used by the checker suffice for every
memory dependency and every write in the ISA semantics. -/
theorem footprint_effect (i : Instr) (s : State) :
    (footprint i).Effect s.r 13 s.mem (fun m => step i {s with mem := m})
      (fun u m => {u with mem := m}) Mem32.write := by
  cases i <;> simp only [footprint, Ref.Effect] <;> try exact fun _ => rfl
  case vtable => intro m; exact set_mem s m _ _
  case vst | vstl =>
    simp only [step, stN, stL, BitVec.add_zero]
    refine ⟨_, ?_, fun _ => rfl⟩
    exact List.length_ofFn
  case vld =>
    intro m h
    simp only [BitVec.add_zero] at h
    simp only [step, ldN, at32, deinterleave h, set_mem]
    rfl
  case vldl =>
    intro m h
    simp only [BitVec.add_zero, Window] at h
    simp only [step, ldL, at32, h, set_mem]
    rfl

def motion (i : Instr) (r : CReg) : Move :=
  if r ∉ writesR i then .up 0 else
    match i with
    | .addi d n k => if d = n then .up k else .unknown
    | .subi d n k => if d = n then .down k else .unknown
    | .vld k .. | .vst k .. => .up (8*k)
    | .vldl k .. | .vstl k .. => .up k
    | _ => .unknown

theorem motion_sound (i : Instr) (s : State) (r : CReg) :
    Move.matches (s.r r) ((step i s).r r) (motion i r) := by
  unfold motion
  split
  · rename_i h; simp [Move.matches, step_r_frame i s r h]
  · rename_i h
    cases i <;> simp [writesR] at h <;> try trivial
    all_goals subst r <;> simp [step, State.setR, Move.matches, ldN, stN, ldL, stL, at32]
    all_goals rename_i d n imm; by_cases e : d = n <;> simp [e]

def access : Model isa CReg 32 where
  reg := State.r
  src := 1
  dst := 0
  len := 2
  sp := 13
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

private theorem encodeProof (s : State) : access.Last (access.buffers s encoded) encoded 0 encode := by
  refine Triple.seq ?_ (access.stackOnly (d := 0) (by dsimp only [Model.buffers]; decide +kernel))
  refine Triple.seq (access.setup (by dsimp only [Model.buffers]; decide +kernel)) ?_
  refine Triple.seq (access.bulk 24 24 32 (geGuard (by decide))
    (by unfold encoded; omega) (by dsimp only [Model.buffers]; decide +kernel)) ?_
  refine Triple.seq (access.bulk 3 3 4 (geGuard (by decide))
    (by unfold encoded; omega) (by dsimp only [Model.buffers]; decide +kernel)) ?_
  exact access.encTails 0 0 (eqGuard (by decide)) (eqGuard (by decide))
    (by dsimp only [Model.buffers]; decide +kernel) (by dsimp only [Model.buffers]; decide +kernel)

private theorem decodeProof (s : State) : access.Last (access.buffers s decoded) decoded 0 decode := by
  refine Triple.seq ?_ (access.stackOnly (d := 0) (by dsimp only [Model.buffers]; decide +kernel))
  refine Triple.seq (access.setup (by dsimp only [Model.buffers]; decide +kernel)) ?_
  refine access.decGuard quad ?_ (by dsimp only [Model.buffers]; decide +kernel)
  refine Triple.seq (access.setup (by dsimp only [Model.buffers]; decide +kernel)) ?_
  refine Triple.seq (access.bulk 36 32 24 (geGuard (by decide))
    (by unfold decoded; omega) (by dsimp only [Model.buffers]; decide +kernel)) ?_
  refine Triple.seq (access.setup (by dsimp only [Model.buffers]; decide +kernel)) ?_
  refine Triple.seq (access.bulk 8 4 3 (geGuard (by decide))
    (by unfold decoded; omega) (by dsimp only [Model.buffers]; decide +kernel)) ?_
  exact access.decTail 0 (by dsimp only [Model.buffers]; decide +kernel)

theorem encode_safe {s u t} (hp : EncPre s) (e : isa.Exec encode s u t) :
    isa.Checked (access.allowed (access.buffers s encoded)) encode s u t :=
  ((encodeProof s) e (access.start s encoded hp.src hp.dst)).1

theorem decode_safe {s u t} (hp : DecPre s) (e : isa.Exec decode s u t) :
    isa.Checked (access.allowed (access.buffers s decoded)) decode s u t :=
  ((decodeProof s) e (access.start s decoded hp.src hp.dst)).1

end VB64.Arm32
