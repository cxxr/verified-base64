import VB64.Rfc
import VB64.Encodable
import VB64.Regression
import Std.Tactic.BVDecide
import Lean

/-!
# What the build proves

Building this file fails unless

* every emitted routine has each theorem that its target needs (`targets`, `special`), and
  the theorem mentions the routine,
* the theorems about the specification exist, and
* no theorem in the project depends on an axiom other than Lean's three standard
  ones and those of `bv_decide`. Each `bv_decide` axiom says that a compiled
  checker accepted a SAT certificate, so the checker runs again here.

It cannot tell whether a theorem says the right thing. Read the statements, and
see Regression.lean for programs that they reject.
-/

namespace VB64.Audit
open Lean Elab Command Meta

/-- A target's list of routines, and the theorems that each of them needs. -/
structure Target where
  list : Name
  count : Nat
  needs : List String

def targets : List Target :=
  [{ list := ``Arm.routines, count := 8, needs := ["_correct", "_ct", "_safe", "_abi"] },
   { list := ``Arm32.routines, count := 4, needs := ["_correct", "_ct", "_safe", "_abi"] },
   -- On x86 the return address is in memory.
   { list := ``X86.routines, count := 12, needs := ["_correct", "_ct", "_safe", "_abi", "_call_safe"] },
   { list := ``X86_32.routines, count := 8, needs := ["_correct", "_ct", "_safe", "_abi", "_call_safe"] },
   -- WebAssembly has no registers to preserve.
   { list := ``Wasm.modules, count := 4, needs := ["_correct", "_ct", "_safe"] }]

def special (routine : String) : List String :=
  if routine.endsWith "Dit" then ["_dit"] else if routine.endsWith "Avx2" then ["_high"] else []

/-- The programs in a target's list. -/
def Target.routines (t : Target) : CommandElabM (List Name) := do
  let env ← getEnv
  let some (.defnInfo d) := env.find? t.list | throwError "{t.list} is not a definition"
  let names := d.value.getUsedConstants.toList.filter fun c =>
    t.list.getPrefix.isPrefixOf c && (env.find? c).any (·.type.isForall)
  unless names.length == t.count do throwError "{t.list} names {names.length} programs, not {t.count}"
  return names

def requireTheorem (name : Name) (mentions : List Name) : CommandElabM Unit := do
  let some (.thmInfo t) := (← getEnv).find? name | throwError "there is no theorem {name}"
  let used := t.type.getUsedConstants
  for m in mentions do
    unless used.contains m do throwError "{name} does not mention {m}"

open Std.Tactic.BVDecide.Reflect in
/-- Whether an axiom may support a theorem. -/
unsafe def trusted (ax : Name) : CommandElabM Bool := do
  if [``propext, ``Classical.choice, ``Quot.sound].contains ax then return true
  let some (.axiomInfo a) := (← getEnv).find? ax | return false
  let_expr Eq ty lhs rhs := a.type | return false
  let_expr verifyBVExpr _ _ := lhs | return false
  unless ty.isConstOf ``Bool && rhs.isConstOf ``true do return false
  liftTermElabM <| evalExpr Bool ty lhs

def specification : List Name :=
  [``decode_encode, ``encode_decode, ``decode_injective,
   ``decodeRaw_encodeRaw, ``encodeRaw_decodeRaw, ``decodeRaw_injective,
   ``Rfc.encode_eq, ``Rfc.encodeRaw_eq, ``Rfc.decode_iff, ``Rfc.decodeRaw_iff]

run_cmd
  for t in targets do
    requireTheorem (t.list.getPrefix ++ `routines_encodable) [t.list]
    for r in ← t.routines do
      for suffix in t.needs ++ special r.getString! do
        requireTheorem (r.appendAfter suffix) [r]
  for name in specification do requireTheorem name []

run_cmd unsafe do
  let env ← getEnv
  let ours (n : Name) := (env.getModuleIdxFor? n).any fun i => (`VB64).isPrefixOf env.header.moduleNames[i.toNat]!
  let theorems := env.constants.fold (init := #[]) fun names n c => if c.isTheorem && ours n then names.push n else names
  let mut checked : NameSet := {}
  for t in theorems do
    for ax in ← collectAxioms t do
      unless checked.contains ax do
        unless ← trusted ax do throwError "{t} depends on the axiom {ax}"
        checked := checked.insert ax
  -- The check must be able to fail.
  if ← trusted ``sorryAx then throwError "the audit accepts sorry"

end VB64.Audit
