import PolymerGas
import Lean.Util.CollectAxioms

/-!
Check all constants in the imported project modules, including private helpers
and generated declarations. Use the same traversal as #print axioms, sharing
the visited set across roots. This file is separate from the proof library.
-/
open Lean

run_cmd do
  let env ← getEnv
  let mut state : CollectAxioms.State := {}
  let mut modules := 0
  let mut roots := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if Name.isPrefixOf `PolymerGas mod then
      modules := modules + 1
      for c in data.constants do
        if c.isAxiom then
          throwError "Project axiom {c.name} in {mod}"
        if c.isUnsafe then
          throwError "Unsafe declaration {c.name} in {mod}"
        roots := roots + 1
        state := ((CollectAxioms.collect c.name).run env |>.run state).2
  unless modules > 1 && roots > 0 do
    throwError "Missing project modules or declarations"
  for ax in state.axioms do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "Unexpected axiom dependency {ax}"
  logInfo m!"Checked {roots} constant entries in {modules} modules including PolymerGas. Axioms {state.axioms}"
