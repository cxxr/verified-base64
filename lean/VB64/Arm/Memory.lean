import VB64.Effects
import VB64.Arm.Dit

set_option linter.unusedSectionVars false

namespace VB64.Arm
open Access VB64.Isa

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Complete data footprint before writeback, including unused vector lanes. -/
def footprint : Instr → Ref Reg
  | .ldrb _ n k => .read n k 1
  | .strb _ n k => .write n k 1
  | .strh _ n k => .write n k 2
  | .strw _ n k => .write n k 4
  | .ld3 _ n => .read n 0 48
  | .ld4 _ n => .read n 0 64
  | .st3 _ n => .write n 0 48
  | .st4 _ n => .write n 0 64
  | .ldrq _ n => .read n 0 16
  | .strq _ n => .write n 0 16
  | .vtable _ k bs => .literal bs.length (16*k)
  | .movz .. | .addi .. | .subi .. | .add .. | .sub .. | .and .. | .orr .. | .eor ..
  | .bic .. | .orn .. | .lsli .. | .lsri .. | .asri .. | .andm .. | .movi .. | .ushr ..
  | .shl .. | .vand .. | .vorr .. | .vsub .. | .tbl4 .. | .tbx4 .. | .umaxv .. | .umov ..
  | .ushl .. | .insw .. | .umovw .. | .mrsDit .. | .ditSet .. => .none

theorem footprint_leak (i : Instr) (s : State) :
    (footprint i).observations s.x 31 = leak i s := by
  cases i <;> simp [footprint, Ref.observations, leak]

private theorem set_mem (s : State) (m : Mem) (t : Reg) (vs : List V) :
    State.setVs {s with mem := m} t vs = { State.setVs s t vs with mem := m } := by
  induction vs generalizing s t with
  | nil => rfl
  | cons v vs ih => exact ih (s.setV t v) _

private theorem deinterleave {m m' : Mem} {base : BitVec 64} {k}
    (h : Window m m' base (16*k)) (j : Fin k) (i : Fin 16) :
    m' (base + BitVec.ofNat 64 (k*i.val+j.val)) = m (base + BitVec.ofNat 64 (k*i.val+j.val)) := by
  have hl := Nat.mul_le_mul_left k (show i.val+1 ≤ 16 from i.isLt)
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm k 16] at hl
  exact h ⟨_, by omega⟩

/-- The same width and address used by the checker suffice for every
memory dependency and every write in the ISA semantics. -/
theorem footprint_effect (i : Instr) (s : State) :
    (footprint i).Effect s.x 31 s.mem (fun m => step i {s with mem := m})
      (fun u m => {u with mem := m}) Mem.write := by
  cases i <;> simp only [footprint, Ref.Effect] <;> try exact fun _ => rfl
  case vtable => intro m; exact set_mem s m _ _
  case ldrb => intro m h; simp only [step, h.first]; rfl
  case ldrq =>
    intro m h
    simp only [BitVec.add_zero, Window] at h
    simp only [step, h]; rfl
  case strb t n k => exact ⟨leBytes (s.x t) 1, rfl, fun _ => rfl⟩
  case strh t n k => exact ⟨leBytes (s.x t) 2, rfl, fun _ => rfl⟩
  case strw t n k => exact ⟨leBytes (s.x t) 4, rfl, fun _ => rfl⟩
  case strq t n => simp only [BitVec.add_zero]; exact ⟨List.ofFn (s.v t), List.length_ofFn, fun _ => rfl⟩
  case st3 | st4 =>
    simp only [step, stN, BitVec.add_zero]
    refine ⟨_, ?_, fun _ => rfl⟩
    exact List.length_ofFn
  case ld3 =>
    intro m h
    simp only [BitVec.add_zero] at h
    simp only [step, ldN, deinterleave (k := 3) h, set_mem]
    rfl
  case ld4 =>
    intro m h
    simp only [BitVec.add_zero] at h
    simp only [step, ldN, deinterleave (k := 4) h, set_mem]
    rfl

def motion (i : Instr) (r : Reg) : Move :=
  if writesX i ≠ some r then .up 0 else
    match i with
    | .addi d n k => if d = n then .up k else .unknown
    | .subi d n k => if d = n then .down k else .unknown
    | .ld3 .. | .st3 .. => .up 48
    | .ld4 .. | .st4 .. => .up 64
    | _ => .unknown

theorem motion_sound (i : Instr) (s : State) (r : Reg) :
    Move.matches (s.x r) ((step i s).x r) (motion i r) := by
  unfold motion
  split
  · rename_i h; simp [Move.matches, step_x_frame i s r h]
  · rename_i h
    cases i <;> simp [writesX] at h <;> try trivial
    all_goals subst r <;> simp [step, State.setX, Move.matches, ldN, stN]
    all_goals rename_i d n imm; by_cases e : d = n <;> simp [e]

def access : Model isa Reg 64 where
  reg := State.x
  src := 1
  dst := 0
  len := 2
  sp := 31
  ref := footprint
  move := motion
  sound := motion_sound

private theorem geGuard {k : Nat} (hk : k < 2^64) (s : State)
    (h : isa.test (.geu 2 k) s = true) : k ≤ access.left s := by
  rw [test_geu hk (s.x 2).isLt (by simp)] at h
  exact of_decide_eq_true h

private theorem eqGuard {k : Nat} (hk : k < 2^64) (s : State)
    (h : isa.test (.eqi 2 k) s = true) : access.left s = k := by
  rw [test_eqi hk (s.x 2).isLt (by simp)] at h
  exact of_decide_eq_true h

private theorem quad (s : State) (ha : isa.test (.aligned4 2) s = true)
    (hz : isa.test (.eqi 2 0) s = false) : 4 ≤ access.left s := by
  rw [test_aligned4 (s.x 2).isLt (by simp)] at ha
  rw [test_eqi (by decide) (s.x 2).isLt (by simp)] at hz
  change 4 ≤ (s.x 2).toNat
  simp at ha hz
  omega

section
variable [Alphabet]

private theorem encodeProof (pad : Bool) (s : State) :
    access.Last (access.buffers s (encCap pad)) (encCap pad) 0 (encodeWith pad) := by
  refine Triple.seq ?_ (access.stackOnly (d := 0) (by verify))
  refine Triple.seq (access.setup (by verify)) ?_
  refine Triple.seq (access.bulk 48 48 64 (geGuard (by decide)) (by cases pad <;> caps) (by verify)) ?_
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
  refine Triple.seq (access.bulk 68 64 48 (geGuard (by decide)) (by caps) (by verify)) ?_
  refine Triple.seq (access.bulk 8 4 3 (geGuard (by decide)) (by caps) (by verify)) ?_
  exact access.decTail 4 (by verify)

private theorem decodeRawProof (s : State) :
    access.Last (access.buffers s (decCap false)) (decCap false) 0 decodeRaw := by
  refine Triple.seq ?_ (access.stackOnly (d := 0) (by verify))
  refine Triple.seq (access.setup (by verify)) ?_
  refine Triple.seq (access.setup (by verify)) ?_
  refine Triple.seq (access.bulk 64 64 48 (geGuard (by decide)) (by caps) (by verify)) ?_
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

omit [Alphabet] in
private theorem ditProof {s : State} {cap : Nat → Nat} {p : P}
    (h : access.Last (access.buffers s cap) cap 0 p) :
    access.Last (access.buffers s cap) cap 0 (withDit p) := by
  refine Triple.seq (access.setup (by dsimp only [Model.buffers]; decide +kernel)) ?_
  refine Triple.seq ?_ (Triple.seq h ?_)
  · apply Triple.branch <;> refine Triple.pre (access.setup ?_) (fun _ a => a.1) <;>
      dsimp only [Model.buffers] <;> decide +kernel
  · apply Triple.branch <;> refine Triple.pre (access.stackOnly ?_) (fun _ a => a.1) <;>
      dsimp only [Model.buffers] <;> decide +kernel

theorem encodeDit_safe {s u t} (hp : EncPre true s) (e : isa.Exec encodeDit s u t) :
    isa.Checked (access.allowed (access.buffers s (encCap true))) encodeDit s u t :=
  ((ditProof (encodeProof true s)) e (access.start s _ hp.src hp.dst)).1

theorem encodeRawDit_safe {s u t} (hp : EncPre false s) (e : isa.Exec encodeRawDit s u t) :
    isa.Checked (access.allowed (access.buffers s (encCap false))) encodeRawDit s u t :=
  ((ditProof (encodeProof false s)) e (access.start s _ hp.src hp.dst)).1

theorem decodeDit_safe {s u t} (hp : DecPre true s) (e : isa.Exec decodeDit s u t) :
    isa.Checked (access.allowed (access.buffers s (decCap true))) decodeDit s u t :=
  ((ditProof (decodeProof s)) e (access.start s _ hp.src hp.dst)).1

theorem decodeRawDit_safe {s u t} (hp : DecPre false s) (e : isa.Exec decodeRawDit s u t) :
    isa.Checked (access.allowed (access.buffers s (decCap false))) decodeRawDit s u t :=
  ((ditProof (decodeRawProof s)) e (access.start s _ hp.src hp.dst)).1

end

end VB64.Arm
