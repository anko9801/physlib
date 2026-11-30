import PhyslibAlpha
import Lean.Util.CollectAxioms

/-!
# Check the axioms of the cold-atom modules

Run `lake env lean scripts/check_cold_atoms.lean` after building `PhyslibAlpha`.
Inspect every imported declaration owned by a cold-atom module, including generated
declarations. Unexpected axioms fail elaboration.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modulePrefix := `PhyslibAlpha.QuantumMechanics.ColdAtoms
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut modules : NameSet := {}
  for (decl, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? decl | continue
    let mod := env.header.moduleNames[idx]!
    unless modulePrefix.isPrefixOf mod do continue
    let unexpected := (← collectAxioms decl).filter (!allowed.contains ·)
    unless unexpected.isEmpty do
      throwError "{decl} uses unexpected axioms: {unexpected}"
    modules := modules.insert mod
    count := count + 1
  if count == 0 then throwError "No cold-atom declarations found"
  logInfo m!"Checked {count} declarations in {modules.toList.length} cold-atom modules."
