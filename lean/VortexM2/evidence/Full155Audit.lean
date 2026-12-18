import VortexM2
import Lean.Util.CollectAxioms

/-! Share the visited set of Lean's own #print axioms traversal across all
theorems from project modules, including private and generated theorems.
The module name test does not depend on the declaration namespace. -/
open Lean

set_option maxHeartbeats 20000000 in
run_cmd do
  let env ← getEnv
  let mut roots : Array Name := #[]
  let mut others : Array Name := #[]
  let mut modules := 0
  let mut aux : Array Name := #[]
  for name in env.header.moduleNames, data in env.header.moduleData do
    if (`VortexM2).isPrefixOf name then
      modules := modules + 1
      for info in data.constants do
        match info with
        | .axiomInfo a =>
          unless a.isUnsafe do throwError "Project axiom {a.name}"
          aux := aux.push a.name
        | .thmInfo t => roots := roots.push t.name
        | _ => unless info.isUnsafe do others := others.push info.name
  if roots.isEmpty then throwError "Empty theorem selection"
  logInfo m!"Safe project axioms 0. Unsafe AxiomInfo entries {aux.size}"
  for name in aux do
    logInfo m!"Unsafe {name}"
  let (_, state) := ((roots.forM CollectAxioms.collect).run env).run {}
  logInfo m!"Project modules {modules}, theorem declarations {roots.size}"
  logInfo m!"Transitive axioms {state.axioms}"
  for a in state.axioms do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
      throwError "Unexpected axiom {a}"
  let (_, allSafe) := ((others.forM CollectAxioms.collect).run env).run state
  logInfo m!"Other safe declarations {others.size}"
  logInfo m!"All safe dependencies {allSafe.axioms}"
  for a in allSafe.axioms do
    unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
      throwError "Unexpected dependency {a}"

#print axioms VortexM2.strict_ge_four
#print axioms VortexM2.Syringa.paired
#print axioms VortexM2.Syringa.correction
#print axioms VortexM2.Syringa.leading
#print axioms VortexM2.Syringa.bound
#print axioms VortexM2.Syringa.value_bound
#print axioms VortexM2.Buxus.along
#print axioms VortexM2.Buxus.along_local
#print axioms VortexM2.Buxus.pair
#print axioms VortexM2.Buxus.angle
#print axioms VortexM2.Buxus.matched
#print axioms VortexM2.Daphne.line_eq
#print axioms VortexM2.Daphne.sound
#print axioms VortexM2.Daphne.apply_valid
#print axioms VortexM2.Daphne.accurate
#print axioms VortexM2.strict_all_of_azalea
#print axioms VortexM2.strict_all_of_lime
