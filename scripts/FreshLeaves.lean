import Lean.CoreM
import Lean.Replay

open Lean

/-! Rebuild a common kernel environment from empty, then replay each leaf
against that same immutable base. Run after an incremental import replay.
The ordinary whole-root checker remains the independent release check. -/

private abbrev Constants := Std.HashMap Name ConstantInfo

private def checkLeaf (base : Kernel.Environment) (cs : Constants) : IO Unit := do
  discard <| base.replay cs

private def partition (env : Environment) (root : Name) :
    IO (Constants × Array (Name × Constants)) := do
  let h := env.header
  unless h.modules.size == h.moduleData.size do
    throw <| IO.userError "inconsistent header"
  let mut internal : NameSet := {}
  let mut found := false
  for m in h.modules, data in h.moduleData do
    if m.module == root then
      found := true
      unless data.constants.isEmpty && data.constNames.isEmpty do
        throw <| IO.userError "expected an import-only root"
    else
      for d in data.imports do
        internal := internal.insert d.module
  unless found do throw <| IO.userError "root missing"
  let mut common := env.constants.map₁
  let mut leaves := #[]
  let mut n := 0
  let mut retained : NameSet := {}
  for m in h.modules, data in h.moduleData do
    if m.module.getPrefix != root || internal.contains m.module then
      for k in data.constNames do retained := retained.insert k
  for m in h.modules, data in h.moduleData do
    let name := m.module
    unless name.getPrefix == root do continue
    unless data.constants.size == data.constNames.size do
      throw <| IO.userError s!"malformed declaration list in {name}"
    let leaf := !internal.contains name
    let mut cs : Constants := {}
    for k in data.constNames, ci in data.constants do
      unless k == ci.name && env.constants.map₁[k]? == some ci do
        throw <| IO.userError s!"shadowed or missing declaration {name} {k}"
      -- Independent leaves can emit identical equation lemmas.
      -- Replay those in each leaf unless the base already provides them.
      if leaf && !retained.contains k then
        if common.contains k then n := n + 1
        cs := cs.insert k ci
        common := common.erase k
    if leaf then
      leaves := leaves.push (name, cs)
  unless n + common.size == env.constants.map₁.size && !leaves.isEmpty do
    throw <| IO.userError "incomplete partition"
  return (common, leaves)

unsafe def main : IO Unit := do
  initSearchPath (← findSysroot)
  let start ← IO.monoMsNow
  let root := `VerifiedTalmud
  Lean.withImportModules #[{module := root}] {} fun env => do
    let (common, leaves) ← partition env root
    IO.println s!"{env.constants.map₁.size} constants, {common.size} common, {leaves.size} leaves"
    let base ← (← mkEmptyEnvironment).toKernelEnv.replay common
    IO.println s!"Rebuilt base from empty in {(← IO.monoMsNow) - start} ms including import"
    let mut jobs := #[]
    for (name, cs) in leaves do
      jobs := jobs.push (name, ← IO.asTask (checkLeaf base cs))
    let mut errors := #[]
    for (name, job) in jobs do
      if let .error e := job.get then errors := errors.push s!"{name}: {e}"
    unless errors.isEmpty do throw <| IO.userError (String.intercalate "\n" errors.toList)
    IO.println s!"Checked {jobs.size} leaves in parallel, total {(← IO.monoMsNow) - start} ms"
