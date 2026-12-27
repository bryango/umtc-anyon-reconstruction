import Solution
import UMTC
import UMTC.Examples.SemionSurgery

/-!
Inspect the thirteen comparator targets, followed by key geometric and
categorical steps. The audit also checks the declarations in each local
module and traces dependencies in the proof of the manifold theorem.
-/

#print axioms UMTC.rt_iff_ofCStar
#print axioms UMTC.rt_reconstruct_ofCStar
#print axioms UMTC.present_by_braids
#print axioms UMTC.braid_iff_ofCStar
#print axioms UMTC.rt_iff
#print axioms UMTC.surgery_partition_iff
#print axioms UMTC.braid_iff
#print axioms UMTC.blackboard_iff
#print axioms UMTC.kirby_invariant
#print axioms UMTC.realize_contraction
#print axioms UMTC.realize_unmarked_contraction
#print axioms UMTC.realize_link_moment
#print axioms UMTC.fusion_coordinates

#print axioms UMTC.RTFormula.reconstruct
#print axioms UMTC.contraction_surgery
#print axioms UMTC.unmarked_contraction_surgery
#print axioms UMTC.extract_contractions
#print axioms UMTC.MarkedLink.momentBraid_surgery
#print axioms UMTC.UnitaryModularCategory.anomaly_of_positive_surgeries
#print axioms UMTC.rt_sphere_one_iff
#print axioms UMTC.Kirby.classification
#print axioms UMTC.Kirby.independence
#print axioms UMTC.Circuit.Gate.Pure.artinWord
#print axioms UMTC.UnitaryModularCategory.separating_braid
#print axioms UMTC.UnitaryModularCategory.separating_surgery

open Lean

set_option maxHeartbeats 3000000 in
run_cmd do
  let env ← getEnv
  let mut modules : Nat := 0
  let mut decls : Nat := 0
  let mut roots : NameSet := {}
  let mut thms : Nat := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    unless m == `Solution || (`UMTC).isPrefixOf m do continue
    modules := modules + 1
    for info in data.constants do
      decls := decls + 1
      if info.isTheorem then thms := thms + 1
      if info.isAxiom then throwError "Unexpected local axiom {info.name}"
      roots := roots.insert info.name
      -- Different modules can generate the same name with different proof terms.
      for dep in info.getUsedConstantsAsSet do
        roots := roots.insert dep
  let kernel := env.toKernelEnv
  let names := roots.toArray
  for name in names do
    unless (kernel.find? name).isSome do throwError "Missing declaration {name}"
  -- Share one traversal of the imported proof graph across all local declarations.
  let results ← CollectAxioms.handleRequest {
    imports := env.header.imports
    searchPath := (← searchPathRef.get).toArray
    consts := names
  } {}
  unless results.size == names.size do
    throwError "Incomplete axiom report"
  for name in names, axioms in results do
    for a in axioms do
      unless #[`propext, `Classical.choice, `Quot.sound].contains a do
        throwError "Unexpected axiom {a} in {name}"
  logInfo m!"Checked {decls} declarations including {thms} theorems in {modules} local modules."

/-- Follow constants in the bodies of definitions and proofs.
Record a shortest path within the project to each reachable declaration. -/
private def proofPaths (env : Environment) (n : Name) : Std.HashMap Name (List Name) := Id.run do
  let mut seen : Std.HashMap Name (List Name) := {(n, [n])}
  let mut queue := #[n]
  let mut idx := 0
  while h : idx < queue.size do
    let t := queue[idx]
    idx := idx + 1
    let some ci := env.find? t | continue
    let some v := ci.value? (allowOpaque := true) | continue
    for k in v.getUsedConstants do
      unless (`UMTC).isPrefixOf (privateToUserName k) do continue
      if seen.contains k then continue
      seen := seen.insert k (k :: seen[t]!)
      queue := queue.push k
  return seen

set_option maxHeartbeats 3000000 in
run_cmd do
  let env ← getEnv
  let paths := proofPaths env `UMTC.rt_iff_ofCStar
  for n in [`UMTC.UnitaryModularCategory.qtrace_closure,
      `UMTC.FramedBraid.surgery_meridian_absolute, `UMTC.Embedding.Braid.smoothing_exists,
      `UMTC.MarkedLink.momentBraid_surgery, `UMTC.finite_moment_match_of_length,
      `UMTC.fiber_indicator_span,
      `UMTC.positive_contraction_link, `UMTC.Wiring.realize_positive,
      `UMTC.compact_moment_match,
      `UMTC.Topology.exterior_of_boundary, `UMTC.Topology.shear_homotopy,
      `UMTC.Topology.signed_fillings] do
    let some p := paths[n]? | throwError "No proof path to {n}"
    logInfo m!"{String.intercalate " → " (p.reverse.map toString)}"
  let experiments := proofPaths env `UMTC.extract_contractions
  for n in [`UMTC.short_evaluation, `UMTC.fiber_indicator_span,
      `UMTC.DualProbe.measured_eq, `UMTC.MarkedLink.joint_dual_moment,
      `UMTC.Wiring.realize_positive, `UMTC.FramedBraid.surgery_meridian_absolute] do
    let some p := experiments[n]? | throwError "No extraction path to {n}"
    logInfo m!"{String.intercalate " → " (p.reverse.map toString)}"
