module

import Lean
meta import Lean.Replay
meta import Lean.Util.CollectAxioms
import all Lean.Util.CollectAxioms

/-!
Run after lake build. Walk all proof dependencies including private ones,
ignoring axiom summaries. Replay every declaration of StressFlex in the
kernel on top of Mathlib. This does not compare the statements to a
separate specification.
-/

open Lean in
run_cmd do
  let mut modules : Array Import := #[{module := `StressFlex}]
  for entry in ← (System.FilePath.mk "StressFlex").readDir do
    if entry.path.extension = some "lean" then
      let some stem := entry.path.fileStem | throwError "Invalid path {entry.path}"
      modules := modules.push { module := `StressFlex ++ Name.mkSimple stem }
  let env ← importModules modules {} (level := .private)
  let mut project : Std.HashMap Name ConstantInfo := {}
  for mod in env.header.modules, data in env.header.moduleData do
    if (`StressFlex).isPrefixOf mod.module then
      unless modules.any (·.module == mod.module) do throwError "Missing source for {mod.module}"
      unless data.isModule do throwError "Missing module header in {mod.module}"
      for ci in data.constants do
        if ci.isUnsafe || ci.isPartial then throwError "Cannot replay {ci.name}"
        if let some prev := project[ci.name]? then
          unless prev.type == ci.type &&
              prev.value? (allowOpaque := true) == ci.value? (allowOpaque := true) do
            throwError "Conflicting declarations of {ci.name}"
        project := project.insert ci.name ci
  for target in [`StressFlex.Family.interior_counterexample, `StressFlex.Family.centre_counterexample,
                 `StressFlex.Family.failure, `StressFlex.planar_stress_flex,
                 `StressFlex.displaced_balance, `StressFlex.displaced_flex,
                 `StressFlex.stress_flex_of_spoke_limits, `StressFlex.stress_flex_of_limits,
                 `StressFlex.stress_flex_of_max_rank, `StressFlex.sphere_stress_flex,
                 `StressFlex.planar_independent, `StressFlex.Pyramid.exterior_counterexample,
                 `StressFlex.simplex_stress_flex, `StressFlex.Torus.flex, `StressFlex.Torus.stress,
                 `StressFlex.Torus.discrepancy, `StressFlex.Torus.failure] do
    let some (.thmInfo _) := project[target]? | throwError "Missing theorem {target}"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut seen : CollectAxioms.State := {}
  for (name, _) in project do
    seen := ((CollectAxioms.collect (fun _ _ => none) name).run env).run seen |>.2
    for ax in seen.axioms do
      unless allowed.contains ax do throwError "{name} depends on forbidden axiom {ax}"
  let base ← importModules #[{module := `Mathlib}] {} (level := .private)
  let checked ← base.toKernelEnv.replay project
  for (name, _) in project do
    unless (checked.find? name).isSome do throwError "Replay missed {name}"
  logInfo m!"Replayed {project.size} declarations in {modules.size} modules. Axioms: {seen.axioms.toList}"
