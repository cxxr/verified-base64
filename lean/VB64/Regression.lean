import VB64.Arm.Memory
import VB64.Arm32.Memory
import VB64.X86.Memory
import VB64.X86_32.Memory
import VB64.Wasm.Memory
import VB64.Encodable

/-! Negative controls: programs that the theorems must reject. The synthetic
programs below are proof fixtures only and are never emitted. -/

namespace VB64.Arm.Regression
open Instr Access

variable [Alphabet]

-- Read the first byte OUTSIDE src, store the same value, then run encode.
def probeOps : List Instr :=
  [add 1 1 2, ldrb 5 1 0, strb 5 1 0, sub 1 1 2]
def probe : P := .seq (.block probeOps) encode

theorem write_same (m : Mem) (a : BitVec 64) :
    m.write a [m a] = m := by
  funext x
  rw [Mem.write_apply]
  split
  · next h =>
    have hz : (x - a).toNat = 0 := by exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h)
    have he : x - a = 0 := BitVec.eq_of_toNat_eq (by simpa using hz)
    have hxa : x = a := by bv_decide
    subst x
    simp
  · rfl

theorem probe_effect (s : State) :
    isa.runBlock probeOps s =
      s.setX 5 ((s.mem (s.x 1 + s.x 2)).zeroExtend 64) := by
  have low (x : Byte) : BitVec.extractLsb' 0 8 (BitVec.setWidth 64 x) = x := by bv_decide
  have restore (a b : BitVec 64) : a + b - b = a := by bv_decide
  simp [probeOps, Isa.runBlock, isa, step, State.setX, leBytes, low, write_same, restore]
  funext r
  by_cases h : r = 1
  · subst r; simp
  · simp [h]

theorem probe_trace (s : State) :
    isa.blockLeak probeOps s = [.addr (s.x 1 + s.x 2), .addr (s.x 1 + s.x 2)] := by
  simp [probeOps, Isa.blockLeak, isa, step, State.setX, leak]

theorem probe_correct (s₀ : State) (hp : EncPre true s₀) :
    isa.Terminates probe s₀ (fun s' =>
      s'.x 0 = BitVec.ofNat 64 (encCap true (s₀.x 2).toNat) ∧
      s'.mem = s₀.mem.write (s₀.x 0) (VB64.encode (s₀.mem.read (s₀.x 1) (s₀.x 2).toNat))) := by
  apply Isa.seq_rule (· = isa.runBlock probeOps s₀) (Isa.block_rule rfl)
  rintro _ rfl
  rw [probe_effect]
  exact encode_correct (s₀.setX 5 ((s₀.mem (s₀.x 1 + s₀.x 2)).zeroExtend 64))
    ⟨hp.src, hp.dst, hp.disj⟩

set_option maxRecDepth 100000

theorem probe_ct {s₁ s₂ s₁' s₂' t₁ t₂}
    (e₁ : isa.Exec probe s₁ s₁' t₁) (e₂ : isa.Exec probe s₂ s₂' t₂)
    (h : ∀ r : Reg, r.val < 3 → s₁.x r = s₂.x r) : t₁ = t₂ := by
  obtain ⟨s, a, b, ea, eb, rfl⟩ := Isa.exec_seq_inv e₁
  obtain ⟨u, c, d, ec, ed, rfl⟩ := Isa.exec_seq_inv e₂
  obtain ⟨rfl, rfl⟩ := Isa.exec_block_inv ea
  obtain ⟨rfl, rfl⟩ := Isa.exec_block_inv ec
  obtain ⟨ht, hp⟩ := ctCert.block_ct probeOps (by decide) _ _ (pubOf_eq_of h)
  rw [ht, encode_ct eb ed (fun _ hr => pub_eq hp (by exact decide_eq_true hr))]

theorem probe_abi {s s' t} (e : isa.Exec probe s s' t) : preserved s' = preserved s :=
  isa.exec_preserves preserved abiOK abiOK_sound (by decide_alphabet) e

theorem probe_keepsDit : isa.progAll keepsDit probe = true := by decide_alphabet

-- Same out-of-bounds prefix under the decoder statement.
def probeDecode : P := .seq (.block probeOps) decode

theorem probeDecode_correct (s₀ : State) (hp : DecPre true s₀) :
    isa.Terminates probeDecode s₀ (fun s' =>
      ∃ W : List Byte, W.length ≤ decCap true (s₀.x 2).toNat ∧ s'.mem = s₀.mem.write (s₀.x 0) W ∧
        match VB64.decode (s₀.mem.read (s₀.x 1) (s₀.x 2).toNat) with
        | some out => out <+: W ∧ s'.x 0 = BitVec.ofNat 64 out.length
        | none => s'.x 0 = BitVec.allOnes 64) := by
  apply Isa.seq_rule (· = isa.runBlock probeOps s₀) (Isa.block_rule rfl)
  rintro _ rfl
  rw [probe_effect]
  exact decode_correct (s₀.setX 5 ((s₀.mem (s₀.x 1 + s₀.x 2)).zeroExtend 64))
    ⟨hp.src, hp.dst, hp.disj⟩

theorem probeDecode_ct {s₁ s₂ s₁' s₂' t₁ t₂}
    (e₁ : isa.Exec probeDecode s₁ s₁' t₁) (e₂ : isa.Exec probeDecode s₂ s₂' t₂)
    (h : ∀ r : Reg, r.val < 3 → s₁.x r = s₂.x r) : t₁ = t₂ := by
  obtain ⟨s, a, b, ea, eb, rfl⟩ := Isa.exec_seq_inv e₁
  obtain ⟨u, c, d, ec, ed, rfl⟩ := Isa.exec_seq_inv e₂
  obtain ⟨rfl, rfl⟩ := Isa.exec_block_inv ea
  obtain ⟨rfl, rfl⟩ := Isa.exec_block_inv ec
  obtain ⟨ht, hp⟩ := ctCert.block_ct probeOps (by decide) _ _ (pubOf_eq_of h)
  rw [ht, decode_ct eb ed (fun _ hr => pub_eq hp (by exact decide_eq_true hr))]

theorem probeDecode_abi {s s' t} (e : isa.Exec probeDecode s s' t) : preserved s' = preserved s :=
  isa.exec_preserves preserved abiOK abiOK_sound (by decide_alphabet) e

-- Both original contracts allow this caller. Neither checked execution
-- may perform the extra read. The same-byte store alone also fails.
def one : State where
  x := fun r => if r = 0 then 8192 else if r = 1 then 4096 else if r = 2 then 1 else 0
  v := fun _ _ => 0
  mem := fun _ => 0
  dit := false

example : EncPre true one := by constructor <;> decide
example : DecPre true one := by constructor <;> decide

theorem probe_rejected (cap : Nat → Nat) (p : P) {u t} :
    ¬ isa.Checked (access.allowed (access.buffers one cap)) (.seq (.block probeOps) p) one u t := by
  intro h
  cases h with
  | seq bad _ =>
    cases bad with
    | block ok =>
      have hread : access.allowed (access.buffers one cap) (.ldrb 5 1 0) (step (.add 1 1 2) one) :=
        ok.2.1
      simp [Access.Model.allowed, Access.Model.buffers, Access.Model.left, access,
        footprint, Span.fits, one, step, State.setX] at hread

example {u t} : ¬ isa.Checked (access.allowed (access.buffers one (encCap true))) probe one u t :=
  probe_rejected (encCap true) encode
example {u t} : ¬ isa.Checked (access.allowed (access.buffers one (decCap true))) probeDecode one u t :=
  probe_rejected (decCap true) decode

example : ¬ access.allowed (access.buffers one (encCap true)) (.strb 5 1 0)
    (step (.ldrb 5 1 0) (step (.add 1 1 2) one)) := by
  change ¬ (8192 ≤ 4097 ∧ _)
  exact fun h => (by decide : ¬ 8192 ≤ 4097) h.1

-- Broken DIT wrappers: one never turns DIT on, one turns it on after the work.
-- Both keep the result, the trace and the caller's DIT, so only `underDit`
-- tells them from `withDit`.
def ditNever (p : P) : P := .seq (.block [mrsDit 4]) (.seq p ditOff)
def ditLate (p : P) : P := .seq (.block [mrsDit 4]) (.seq p (.seq ditOn ditOff))

theorem checked_left {g : Instr → State → Prop} {p q : P} {s u t} (c : isa.Checked g (.seq p q) s u t) :
    ∃ u' t', isa.Checked g p s u' t' := by cases c with | seq a _ => exact ⟨_, _, a⟩

theorem checked_head {g : Instr → State → Prop} {i is} {s u : State} {t}
    (c : isa.Checked g (.block (i :: is)) s u t) : g i s := by cases c with | block ok => exact ok.1

theorem encode_needs_dit {s u : State} {t} (h : s.dit = false) : ¬ isa.Checked underDit encode s u t := by
  intro c
  obtain ⟨_, _, c⟩ := checked_left c
  obtain ⟨_, _, c⟩ := checked_left c
  exact (checked_head c).elim (by simp [h]) id

theorem decode_needs_dit {s u : State} {t} (h : s.dit = false) : ¬ isa.Checked underDit decode s u t := by
  intro c
  obtain ⟨_, _, c⟩ := checked_left c
  obtain ⟨_, _, c⟩ := checked_left c
  exact (checked_head c).elim (by simp [h]) id

theorem wrapper_rejected {p rest : P} (hp : ∀ {s u : State} {t}, s.dit = false → ¬ isa.Checked underDit p s u t)
    {u t} : ¬ isa.Checked underDit (.seq (.block [mrsDit 4]) (.seq p rest)) one u t := by
  intro c
  cases c with | seq a b => cases a with | block => cases b with | seq c _ => exact hp rfl c

example {u t} : ¬ isa.Checked underDit (ditNever encode) one u t := wrapper_rejected encode_needs_dit
example {u t} : ¬ isa.Checked underDit (ditLate encode) one u t := wrapper_rejected encode_needs_dit
example {u t} : ¬ isa.Checked underDit (ditNever decode) one u t := wrapper_rejected decode_needs_dit
example {u t} : ¬ isa.Checked underDit (ditLate decode) one u t := wrapper_rejected decode_needs_dit

-- 12 consumed, 16 touched. The real guard is 16.
example : access.verify 0 0 true ⟨0,0,0,0⟩ ⟨12,16,12,0⟩ encVec12 = false := by decide +kernel
example : access.canAccess 0 0 true ⟨0,0,0,0⟩ (.vtable 16 4 [0]) = false := by decide

end VB64.Arm.Regression

namespace VB64.X86.Regression
open Access

attribute [local instance] Alphabet.std
-- Deliberately bad caller. Set RDI = RSP. The return word is 0x400000.
def aliasState : State where
  r := fun i => if i = rsi then 0x2000 else if i = rdx then 6 else
    if i = rdi ∨ i = 4 then 0x1008 else 0
  x := fun _ _ => 0
  y := fun _ _ => 0
  mem := fun a => if a = 0x100a then 0x40 else 0

def retSlot (s : State) : BitVec 64 :=
  ofLeBytes 64 (s.mem.read (s.r 4) 8)

theorem allowed : EncPre true aliasState := by constructor <;> decide

-- The unmodified encoder and its preservation theorem allow the saved
-- return address to change. The printer appends ret outside the model.
theorem return_slot :
    retSlot aliasState = 0x400000 ∧
    ∃ s t, isa.Exec encodeScalar aliasState s t ∧
      preserved s = preserved aliasState ∧ retSlot s = 0x4141414141414141 := by
  obtain ⟨s, t, e, _, hm⟩ := encodeScalar_correct aliasState allowed
  have hp := encodeScalar_abi e
  have hsp : s.r 4 = aliasState.r 4 := congrFun hp 4
  refine ⟨by decide, s, t, e, hp, ?_⟩
  unfold retSlot
  rw [hsp, hm]
  decide

example : ¬ ReturnSlot aliasState (encCap true) := by unfold ReturnSlot; decide

-- The four 16-byte AVX2 loads together require 52 accessible bytes.
example : access.verify 0 0 true ⟨0,0,0,0⟩ ⟨48,64,48,0⟩ encAvxBody = false := by decide +kernel

-- The unpadded decoder's output is exact, so a three-byte final store fails.
example : access.verify 0 0 true ⟨2,0,0,0⟩ ⟨2,1,0,0⟩ (decTwo ++ [.stb rdi 0 rax]) = false := by decide +kernel

end VB64.X86.Regression

namespace VB64.Arm32.Regression

example : access.canAccess 0 0 true ⟨23,32,24,0⟩ (.vld 3 0 1) = false := by decide
example : access.canAccess 0 0 true ⟨24,31,24,0⟩ (.vst 4 0 0) = false := by decide

end VB64.Arm32.Regression

namespace VB64.X86_32.Regression

-- A fifth save below a scalar frame and a load past the final argument.
example : access.canAccess 16 16 false ⟨0,0,0,16⟩ (.push ebp) = false := by decide
example : access.canAccess 16 16 false ⟨0,0,0,16⟩ (.ld32 eax esp 29) = false := by decide

end VB64.X86_32.Regression

namespace VB64.Wasm.Regression

-- The vector encoder consumes 12 bytes but loads 16.
example : access.verify 0 0 true ⟨0,0,0,0⟩ ⟨12,16,12,0⟩ encVecBody = false := by decide +kernel
-- A four-byte load for three leftover chars.
example : access.canAccess 0 0 true ⟨3,2,0,0⟩ (.ld32 4 1 0) = false := by decide

end VB64.Wasm.Regression

namespace VB64.Regression
-- A candidate bug that the formal preconditions rule out. The two ranges
-- must fit together, so the maximum output fits signed ptrdiff_t.
theorem cap_bound (src dst n half : Nat)
    (hs : src + n < 2 * half)
    (hd : dst + n / 4 * 3 < 2 * half)
    (h : dst + n / 4 * 3 ≤ src ∨ src + n ≤ dst) :
    n / 4 * 3 < half := by omega

theorem arm64_safe (s : Arm.State) (hp : Arm.DecPre true s) :
    (s.x 2).toNat / 4 * 3 < 2^63 :=
  cap_bound (s.x 1).toNat (s.x 0).toNat _ _ hp.src hp.dst hp.disj

theorem arm32_safe (s : Arm32.State) (hp : Arm32.DecPre true s) :
    (s.r 2).toNat / 4 * 3 < 2^31 :=
  cap_bound (s.r 1).toNat (s.r 0).toNat _ _ hp.src hp.dst hp.disj

theorem x64_safe (s : X86.State) (hp : X86.DecPre true s) :
    (s.r X86.rdx).toNat / 4 * 3 < 2^63 :=
  cap_bound (s.r X86.rsi).toNat (s.r X86.rdi).toNat _ _ hp.src hp.dst hp.disj

theorem i686_safe (s : X86_32.State) (tbls : List (List Byte)) (hp : X86_32.DecPre32 true tbls s) :
    (X86_32.arg s 2).toNat / 4 * 3 < 2^31 :=
  cap_bound (X86_32.arg s 1).toNat (X86_32.arg s 0).toNat _ _ hp.src hp.dst hp.disj

theorem wasm_safe (s : Wasm.State) (hp : Wasm.DecPre true s) :
    (s.r 2).toNat / 4 * 3 < 2^31 :=
  cap_bound (s.r 1).toNat (s.r 0).toNat _ _ hp.src hp.dst hp.disj

-- Operands that the model allows and the hardware does not have.
example : Arm.encodable (.lsli 0 0 64) = false := by decide
example : Arm32.encodable (.vshl 0 0 8) = false := by decide
example : Arm32.encodable (.addi 15 0 0) = false := by decide
example : X86.encodable (.shli 0 64) = false := by decide
example : X86_32.encodable (.stb 0 0 X86_32.esp) = false := by decide
example : Wasm.encodable (.vshr 0 0 8) = false := by decide

-- A checked encoded-length helper can reject before performing n + 2.
theorem enc_fit (n limit : Nat) : (n+2)/3*4 ≤ limit ↔ n ≤ (limit/4)*3 := by omega

end VB64.Regression
