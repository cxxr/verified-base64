import VB64.X86_32.Lemmas

/-!
# i686: constant time

Every function is `prologue; body; epilogue`. The prologue and epilogue only
address memory relative to esp, so their observations depend on esp alone
(certificate `kEsp`). The body is checked against `kMain`, whose public
registers are esp, ebp (n), esi (src) and edi (dst); after the prologue these
hold the incoming esp and the three argument words. So two runs that agree on
esp and on the argument words `dst, src, n` produce identical traces,
whatever the input bytes (`*_ct`).
-/

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace VB64.X86_32
open Instr

section
variable (isPub : Reg → Bool)

def pubOf (s : State) : Reg → BitVec 32 := fun r => if isPub r then s.r r else 0

def okI : Instr → Bool
  | .mov d s | .add d s | .sub d s | .and d s | .or d s | .xor d s => !isPub d || isPub s
  | .ldb d b _ | .ld32 d b _ => isPub b && !isPub d
  | .stb b _ _ | .loadu _ b _ | .storeu b _ _ | .storeq b _ _ | .stored b _ _ => isPub b
  | .pmovmskb d _ | .pop d => !isPub d
  | _ => true

def okC : Cond → Bool
  | .geu r _ | .eqi r _ | .aligned4 r => isPub r

theorem pub_eq {s₁ s₂ : State} (h : pubOf isPub s₁ = pubOf isPub s₂) {r : Reg} (hr : isPub r = true) :
    s₁.r r = s₂.r r := by
  have := congrFun h r; simpa [pubOf, hr] using this

theorem pubOf_setR {s₁ s₂ : State} (h : pubOf isPub s₁ = pubOf isPub s₂) (d : Reg) {v₁ v₂ : BitVec 32}
    (hv : isPub d = true → v₁ = v₂) : pubOf isPub (s₁.setR d v₁) = pubOf isPub (s₂.setR d v₂) := by
  funext r
  simp only [pubOf, State.setR]
  by_cases hr : isPub r = true
  · by_cases hrd : r = d
    · subst hrd; simp [hr, hv hr]
    · simp [hr, hrd, pub_eq isPub h hr]
  · simp [hr]

@[simp] theorem pubOf_setX (s : State) (d : X) (v : V) : pubOf isPub (s.setX d v) = pubOf isPub s := rfl
@[simp] theorem pubOf_mem (s : State) (m : Mem) : pubOf isPub { s with mem := m } = pubOf isPub s := rfl

theorem okI_sound (hsp : isPub esp = true) : ∀ i, okI isPub i = true → ∀ s₁ s₂,
    pubOf isPub s₁ = pubOf isPub s₂ →
    leak i s₁ = leak i s₂ ∧ pubOf isPub (step i s₁) = pubOf isPub (step i s₂) := by
  intro i hi s₁ s₂ h
  have hx : ∀ r, isPub r = true → s₁.r r = s₂.r r := fun _ hr => pub_eq isPub h hr
  cases i <;> simp only [okI, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true] at hi
  case mov | add | sub | and | or | xor =>
    refine ⟨rfl, pubOf_setR isPub h _ (fun hd => ?_)⟩
    rcases hi with hi | hi <;> simp_all
  case movi | not | neg | addi | subi | andi | shli | shri | sari =>
    exact ⟨rfl, pubOf_setR isPub h _ (fun hd => by simp_all)⟩
  case ldb d b off =>
    refine ⟨by simp [leak, ea, hx b hi.1], pubOf_setR isPub h _ (fun hd => by simp_all)⟩
  case ld32 d b off =>
    refine ⟨by simp [leak, ea, hx b hi.1], pubOf_setR isPub h _ (fun hd => by simp_all)⟩
  case stb | loadu | storeu | storeq | stored =>
    exact ⟨by simp [leak, ea, hx _ hi], by simp [step, h]⟩
  case push | pushi =>
    refine ⟨by simp [leak, hx _ hsp], ?_⟩
    simp only [step, pubOf_mem]
    exact pubOf_setR isPub h _ (fun _ => by rw [hx _ hsp])
  case pop d =>
    refine ⟨by simp [leak, hx _ hsp], ?_⟩
    simp only [step]
    exact pubOf_setR isPub (pubOf_setR isPub h _ (fun _ => by rw [hx _ hsp])) _ (fun hd => by simp_all)
  case pmovmskb => exact ⟨rfl, pubOf_setR isPub h _ (fun hd => by simp_all)⟩
  all_goals exact ⟨rfl, by simp [step, h]⟩

def quiet : Instr → Bool
  | .ldb .. | .stb .. | .ld32 .. | .loadu .. | .storeu .. | .storeq .. | .stored .. | .push .. | .pushi ..
  | .pop .. => false
  | _ => true

def mkCert (hsp : isPub esp = true) : Isa.CTCert isa where
  Pub := Reg → BitVec 32
  pub := pubOf isPub
  okI := okI isPub
  okC := okC isPub
  hI := okI_sound isPub hsp
  hC := by
    intro c hc s₁ s₂ h
    cases c <;> simp only [okC] at hc <;> simp [isa, test, pub_eq isPub h hc]
  quiet := quiet
  hQ := by intro i hi s; cases i <;> simp_all [quiet, isa, leak]

end

def isEsp (r : Reg) : Bool := r = esp
/-- esp, ebp, esi, edi. -/
def isMain (r : Reg) : Bool := 4 ≤ r.val

def kEsp : Isa.CTCert isa := mkCert isEsp (by decide)
def kMain : Isa.CTCert isa := mkCert isMain (by decide)

/-- The argument words `dst, src, n` of a cdecl call. -/
def arg (s : State) (k : Nat) : BitVec 32 := rd32 s.mem (s.r esp + BitVec.ofNat 32 (4 * k + 4))

def argLoads : List Instr := [ ld32 eax esp 4, ld32 ecx esp 8, ld32 edx esp 12 ]
def savePush : List Instr := [ push ebp, push ebx, push esi, push edi ]
def argMoves : List Instr := [ mov edi eax, mov esi ecx, mov ebp edx ]

theorem prologue_split (tbls : List (List Byte)) :
    prologue tbls = argLoads ++ savePush ++ tbls.reverse.flatMap pushTbl ++ argMoves := rfl

theorem argLoads_r (s : State) : (isa.runBlock argLoads s).r eax = arg s 0 ∧
    (isa.runBlock argLoads s).r ecx = arg s 1 ∧ (isa.runBlock argLoads s).r edx = arg s 2 := by
  simp only [argLoads]; rsimp; simp [arg, eax, ecx, edx, esp]

/-- After the prologue, dst, src and n are in edi, esi and ebp. -/
theorem prologue_args (tbls : List (List Byte)) (extra : List Instr)
    (hw : extra.all (rIn [eax, ecx, edx, ebx]) = true)
    (hpush : (tbls.reverse.flatMap pushTbl).all (rIn [esp]) = true) (s : State) :
    (isa.runBlock (prologue tbls ++ extra) s).r edi = arg s 0 ∧
    (isa.runBlock (prologue tbls ++ extra) s).r esi = arg s 1 ∧
    (isa.runBlock (prologue tbls ++ extra) s).r ebp = arg s 2 := by
  rw [prologue_split]
  repeat rw [Isa.runBlock_append]
  obtain ⟨a0, a1, a2⟩ := argLoads_r s
  generalize isa.runBlock argLoads s = s1 at a0 a1 a2
  have p : ∀ r, r ∉ [esp] → (isa.runBlock savePush s1).r r = s1.r r :=
    fun r hr => r_block [esp] (by decide) s1 r hr
  generalize isa.runBlock savePush s1 = s2 at p
  have q : ∀ r, r ∉ [esp] → (isa.runBlock (tbls.reverse.flatMap pushTbl) s2).r r = s2.r r :=
    fun r hr => r_block [esp] hpush s2 r hr
  generalize isa.runBlock (tbls.reverse.flatMap pushTbl) s2 = s3 at q
  have e : ∀ r, r ∉ [eax, ecx, edx, ebx] → (isa.runBlock extra (isa.runBlock argMoves s3)).r r =
      (isa.runBlock argMoves s3).r r := fun r hr => r_block _ hw _ r hr
  refine ⟨?_, ?_, ?_⟩
  · rw [e _ (by decide)]; simp only [argMoves]; rsimp
    simp only [edi, esi, ebp, eax, ecx, edx, esp] at q p a0 a1 a2 ⊢
    simp (config := {decide := true}) only [if_true, if_false]
    rw [q _ (by decide), p _ (by decide), a0]
  · rw [e _ (by decide)]; simp only [argMoves]; rsimp
    simp only [edi, esi, ebp, eax, ecx, edx, esp] at q p a0 a1 a2 ⊢
    simp (config := {decide := true}) only [if_true, if_false]
    rw [q _ (by decide), p _ (by decide), a1]
  · rw [e _ (by decide)]; simp only [argMoves]; rsimp
    simp only [edi, esi, ebp, eax, ecx, edx, esp] at q p a0 a1 a2 ⊢
    simp (config := {decide := true}) only [if_true, if_false]
    rw [q _ (by decide), p _ (by decide), a2]

theorem exec_block_inv {is : List Instr} {s s' : State} {t : List Obs} (e : isa.Exec (.block is) s s' t) :
    s' = isa.runBlock is s ∧ t = isa.blockLeak is s := by
  cases e; exact ⟨rfl, rfl⟩

theorem exec_seq_inv {p q : P} {s s' : State} {t : List Obs} (e : isa.Exec (.seq p q) s s' t) :
    ∃ s₁ t₁ t₂, isa.Exec p s s₁ t₁ ∧ isa.Exec q s₁ s' t₂ ∧ t = t₁ ++ t₂ := by
  cases e with | seq a b => exact ⟨_, _, _, a, b, rfl⟩

theorem kEsp_pub {s₁ s₂ : State} (h : s₁.r esp = s₂.r esp) : kEsp.pub s₁ = kEsp.pub s₂ := by
  show pubOf isEsp s₁ = pubOf isEsp s₂
  funext r; simp only [pubOf, isEsp]
  by_cases hr : r = esp
  · subst hr; simp [h]
  · simp [hr]

/-- Noninterference for `prologue; body; epilogue` with the body checked by `kMain`. -/
theorem framed_ct (pro : List Instr) (body : P) (epi : List Instr)
    (hargs : ∀ s, (isa.runBlock pro s).r edi = arg s 0 ∧ (isa.runBlock pro s).r esi = arg s 1 ∧
      (isa.runBlock pro s).r ebp = arg s 2)
    (hpro : pro.all (okI isEsp) = true)
    (hbody : kMain.progOK body = true) (hepi : epi.all (okI isEsp) = true)
    {s₁ s₂ s₁' s₂' t₁ t₂}
    (e₁ : isa.Exec (.seq (.block pro) (.seq body (.block epi))) s₁ s₁' t₁)
    (e₂ : isa.Exec (.seq (.block pro) (.seq body (.block epi))) s₂ s₂' t₂)
    (hsp : s₁.r esp = s₂.r esp) (ha : ∀ k, k < 3 → arg s₁ k = arg s₂ k) : t₁ = t₂ := by
  obtain ⟨u₁, tp₁, tr₁, p₁, r₁, rfl⟩ := exec_seq_inv e₁
  obtain ⟨u₂, tp₂, tr₂, p₂, r₂, rfl⟩ := exec_seq_inv e₂
  obtain ⟨v₁, tb₁, te₁, b₁, q₁, rfl⟩ := exec_seq_inv r₁
  obtain ⟨v₂, tb₂, te₂, b₂, q₂, rfl⟩ := exec_seq_inv r₂
  obtain ⟨rfl, rfl⟩ := exec_block_inv p₁
  obtain ⟨rfl, rfl⟩ := exec_block_inv p₂
  obtain ⟨-, rfl⟩ := exec_block_inv q₁
  obtain ⟨-, rfl⟩ := exec_block_inv q₂
  obtain ⟨tp, pp⟩ := kEsp.block_ct _ hpro _ _ (kEsp_pub hsp)
  have hsp' : (isa.runBlock pro s₁).r esp = (isa.runBlock pro s₂).r esp := pub_eq isEsp pp (r := esp) (by decide)
  obtain ⟨d1, i1, n1⟩ := hargs s₁
  obtain ⟨d2, i2, n2⟩ := hargs s₂
  have hM : kMain.pub (isa.runBlock pro s₁) = kMain.pub (isa.runBlock pro s₂) := by
    show pubOf isMain _ = pubOf isMain _
    funext r; simp only [pubOf, isMain]
    by_cases h : 4 ≤ r.val
    · simp only [h, decide_true, if_true]
      obtain ⟨n, hn⟩ := r
      simp only at h
      have : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · exact hsp'
      · exact n1.trans ((ha 2 (by decide)).trans n2.symm)
      · exact i1.trans ((ha 1 (by decide)).trans i2.symm)
      · exact d1.trans ((ha 0 (by decide)).trans d2.symm)
    · simp [h]
  obtain ⟨tb, pb⟩ := kMain.noninterference hbody b₁ b₂ hM
  have hsp2 : v₁.r esp = v₂.r esp := pub_eq isMain pb (r := esp) (by decide)
  obtain ⟨te, -⟩ := kEsp.block_ct _ hepi _ _ (kEsp_pub hsp2)
  rw [tp, tb, te]

section
set_option maxRecDepth 100000
variable [Alphabet]

theorem encodeSsse3With_ct (pad : Bool) {s₁ s₂ s₁' s₂' t₁ t₂} (e₁ : isa.Exec (encodeSsse3With pad) s₁ s₁' t₁)
    (e₂ : isa.Exec (encodeSsse3With pad) s₂ s₂' t₂) (hsp : s₁.r esp = s₂.r esp)
    (ha : ∀ k, k < 3 → arg s₁ k = arg s₂ k) : t₁ = t₂ :=
  framed_ct _ _ _ (fun s => by simpa using prologue_args encTbls [] (by decide_alphabet) (by decide_alphabet) s)
    (by decide_alphabet) (by cases pad <;> decide_alphabet) (by decide_alphabet) e₁ e₂ hsp ha

theorem encodeSsse3_ct {s₁ s₂ s₁' s₂' t₁ t₂} (e₁ : isa.Exec encodeSsse3 s₁ s₁' t₁)
    (e₂ : isa.Exec encodeSsse3 s₂ s₂' t₂) (hsp : s₁.r esp = s₂.r esp)
    (ha : ∀ k, k < 3 → arg s₁ k = arg s₂ k) : t₁ = t₂ := encodeSsse3With_ct true e₁ e₂ hsp ha

theorem encodeRawSsse3_ct {s₁ s₂ s₁' s₂' t₁ t₂} (e₁ : isa.Exec encodeRawSsse3 s₁ s₁' t₁)
    (e₂ : isa.Exec encodeRawSsse3 s₂ s₂' t₂) (hsp : s₁.r esp = s₂.r esp)
    (ha : ∀ k, k < 3 → arg s₁ k = arg s₂ k) : t₁ = t₂ := encodeSsse3With_ct false e₁ e₂ hsp ha

theorem encodeScalarWith_ct (pad : Bool) {s₁ s₂ s₁' s₂' t₁ t₂} (e₁ : isa.Exec (encodeScalarWith pad) s₁ s₁' t₁)
    (e₂ : isa.Exec (encodeScalarWith pad) s₂ s₂' t₂) (hsp : s₁.r esp = s₂.r esp)
    (ha : ∀ k, k < 3 → arg s₁ k = arg s₂ k) : t₁ = t₂ :=
  framed_ct _ _ _ (fun s => by simpa using prologue_args [] [] (by decide) (by decide) s)
    (by decide_alphabet) (by cases pad <;> decide_alphabet) (by decide_alphabet) e₁ e₂ hsp ha

theorem encodeScalar_ct {s₁ s₂ s₁' s₂' t₁ t₂} (e₁ : isa.Exec encodeScalar s₁ s₁' t₁)
    (e₂ : isa.Exec encodeScalar s₂ s₂' t₂) (hsp : s₁.r esp = s₂.r esp)
    (ha : ∀ k, k < 3 → arg s₁ k = arg s₂ k) : t₁ = t₂ := encodeScalarWith_ct true e₁ e₂ hsp ha

theorem encodeRawScalar_ct {s₁ s₂ s₁' s₂' t₁ t₂} (e₁ : isa.Exec encodeRawScalar s₁ s₁' t₁)
    (e₂ : isa.Exec encodeRawScalar s₂ s₂' t₂) (hsp : s₁.r esp = s₂.r esp)
    (ha : ∀ k, k < 3 → arg s₁ k = arg s₂ k) : t₁ = t₂ := encodeScalarWith_ct false e₁ e₂ hsp ha

theorem decodeSsse3_ct {s₁ s₂ s₁' s₂' t₁ t₂} (e₁ : isa.Exec decodeSsse3 s₁ s₁' t₁)
    (e₂ : isa.Exec decodeSsse3 s₂ s₂' t₂) (hsp : s₁.r esp = s₂.r esp)
    (ha : ∀ k, k < 3 → arg s₁ k = arg s₂ k) : t₁ = t₂ :=
  framed_ct _ _ _ (fun s => prologue_args decTbls _ (by decide_alphabet) (by decide_alphabet) s)
    (by decide_alphabet) (by decide_alphabet) (by decide_alphabet) e₁ e₂ hsp ha

theorem decodeRawSsse3_ct {s₁ s₂ s₁' s₂' t₁ t₂} (e₁ : isa.Exec decodeRawSsse3 s₁ s₁' t₁)
    (e₂ : isa.Exec decodeRawSsse3 s₂ s₂' t₂) (hsp : s₁.r esp = s₂.r esp)
    (ha : ∀ k, k < 3 → arg s₁ k = arg s₂ k) : t₁ = t₂ :=
  framed_ct _ _ _ (fun s => prologue_args decTbls _ (by decide_alphabet) (by decide_alphabet) s)
    (by decide_alphabet) (by decide_alphabet) (by decide_alphabet) e₁ e₂ hsp ha

theorem decodeScalar_ct {s₁ s₂ s₁' s₂' t₁ t₂} (e₁ : isa.Exec decodeScalar s₁ s₁' t₁)
    (e₂ : isa.Exec decodeScalar s₂ s₂' t₂) (hsp : s₁.r esp = s₂.r esp)
    (ha : ∀ k, k < 3 → arg s₁ k = arg s₂ k) : t₁ = t₂ :=
  framed_ct _ _ _ (fun s => prologue_args [] _ (by decide) (by decide) s)
    (by decide_alphabet) (by decide_alphabet) (by decide_alphabet) e₁ e₂ hsp ha

theorem decodeRawScalar_ct {s₁ s₂ s₁' s₂' t₁ t₂} (e₁ : isa.Exec decodeRawScalar s₁ s₁' t₁)
    (e₂ : isa.Exec decodeRawScalar s₂ s₂' t₂) (hsp : s₁.r esp = s₂.r esp)
    (ha : ∀ k, k < 3 → arg s₁ k = arg s₂ k) : t₁ = t₂ :=
  framed_ct _ _ _ (fun s => prologue_args [] _ (by decide) (by decide) s)
    (by decide_alphabet) (by decide_alphabet) (by decide_alphabet) e₁ e₂ hsp ha

end

end VB64.X86_32
