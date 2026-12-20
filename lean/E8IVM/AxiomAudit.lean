/-
Compile-time Lean 4 Kernel Axiom Auditor for the entire `E8IVM` library.

Iterates over EVERY constant in the environment under the `E8IVM.*` namespace:
  1. Rejects ANY custom axiom declaration in `E8IVM.*`.
  2. Runs `Lean.collectAxioms` on EVERY theorem in `E8IVM.*` and rejects ANY theorem
     depending transitively on any axiom outside the 3 standard Lean kernel axioms:
       `{propext, Classical.choice, Quot.sound}`.
     (This mechanically guarantees zero unfinished proofs, zero compiler-trusted boolean
     reductions, and zero custom postulates across the entire verification suite.)
-/
import E8IVM
import Lean

namespace E8IVM.AxiomAudit

open Lean Meta

private def allowedKernelAxioms : List Name :=
  [`propext, `Classical.choice, `Quot.sound]

#eval show MetaM Unit from do
  let env ← getEnv
  let (thmNames, customAxioms) :=
    env.constants.fold (init := (#[], #[])) fun (thms, axs) name cinfo =>
      if (`E8IVM).isPrefixOf name then
        match cinfo with
        | .thmInfo _ => (thms.push name, axs)
        | .axiomInfo _ => (thms, axs.push name)
        | _ => (thms, axs)
      else (thms, axs)
  if !customAxioms.isEmpty then
    throwError m!"E8IVM AXIOM AUDIT FAILED: custom axiom declarations found: {customAxioms.toList}"
  if thmNames.isEmpty then
    throwError "E8IVM AXIOM AUDIT FAILED: no theorems found under E8IVM.*"
  let mut violations : Array String := #[]
  for name in thmNames do
    let used ← Lean.collectAxioms name
    let bad := used.filter fun ax => !(allowedKernelAxioms.contains ax)
    if !bad.isEmpty then
      violations := violations.push s!"{name}: forbidden axioms {bad.toList}"
  if !violations.isEmpty then
    throwError m!"E8IVM AXIOM AUDIT FAILED ({violations.size} violations):\n{"\n".intercalate violations.toList}"
  logInfo m!"E8IVM KERNEL AXIOM AUDIT PASSED: {thmNames.size} theorems verified under E8IVM.* using ONLY standard Lean axioms \{propext, Classical.choice, Quot.sound}."

end E8IVM.AxiomAudit
