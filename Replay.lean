import Lean.CoreM
import Lean.Replay

/-!
# Recheck the local proofs in Lean's kernel

Run `lake env lean --run Replay.lean` after building the implementation,
library and semion example. Only external dependencies are imported into
the base environment. Generated equation lemmas can have the same name in
several modules. Give each additional proof a fresh name for this check.
-/

open Lean

private def inProject (m : Name) : Bool :=
  m == `Solution || (`UMTC).isPrefixOf m

private def duplicate (ci prev : ConstantInfo) (k : Nat) : IO (Name × ConstantInfo) := do
  let .thmInfo thm := ci | throw <| IO.userError s!"Duplicate declaration {ci.name}"
  unless prev.isTheorem && ci.type == prev.type && ci.levelParams == prev.levelParams do
    throw <| IO.userError s!"Inconsistent equation lemma {ci.name}"
  let n := Name.num `Replay.copy k
  return (n, .thmInfo { thm with name := n, all := [n] })

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let roots : Array Import := #[{ module := `Solution }, { module := `UMTC },
    { module := `UMTC.Examples.SemionSurgery }]
  let impl ← importModules roots {}
  let mut imports : Array Name := #[]
  for m in impl.header.moduleNames, data in impl.header.moduleData do
    if m == `Challenge then throw <| IO.userError "Reference module imported"
    unless inProject m do continue
    for i in data.imports do
      if !inProject i.module && !imports.contains i.module then
        imports := imports.push i.module
  let deps ← importModules (imports.map fun m => {module := m}) {}
  for m in deps.header.moduleNames do
    if inProject m || m == `Challenge then throw <| IO.userError s!"Unexpected dependency {m}"
  let mut checked := deps.toKernelEnv
  let mut checkedCount := 0
  let mut count := 0
  let mut proofs := 0
  let mut omitted := 0
  let mut copies := 0
  for m in impl.header.moduleNames, data in impl.header.moduleData do
    unless inProject m do continue
    let mut decls : Std.HashMap Name ConstantInfo := {}
    for ci in data.constants do
      if ci.isAxiom then throw <| IO.userError s!"Project axiom {ci.name}"
      if ci.isUnsafe || ci.isPartial then
        if ci.isTheorem then throw <| IO.userError s!"Unexpected theorem {ci.name}"
        omitted := omitted + 1
        continue
      if ci.isTheorem then proofs := proofs + 1
      if let some prev := decls[ci.name]? <|> checked.find? ci.name then
        let (n, c) ← duplicate ci prev copies
        copies := copies + 1
        decls := decls.insert n c
      else
        decls := decls.insert ci.name ci
    let start ← IO.monoMsNow
    checked ← checked.replay decls
    for (n, _) in decls do
      unless (checked.find? n).isSome do throw <| IO.userError s!"Missing declaration {n}"
    checkedCount := checkedCount + decls.size
    count := count + 1
    let elapsed := (← IO.monoMsNow) - start
    if count % 50 == 0 || elapsed ≥ 1000 then
      IO.println s!"Module {count}, {m} ({elapsed} ms)."
      (← IO.getStdout).flush
  IO.println s!"Checked {checkedCount} declarations including {proofs} theorem entries in {count} modules."
  IO.println s!"Renamed {copies} repeated proofs. Skipped {omitted} unsafe or partial definitions."
  IO.println "Kernel replay passed."
