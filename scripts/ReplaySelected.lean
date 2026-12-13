import LeanChecker

open Lean

/-! Share the immutable import environment for the common Catalog-only case.
Each replay starts from that same base, never from a sibling's result.
Compare the actual compiled imports including flags and order. Use the pinned
toolchain's replayFromImports for any other shape, including split oleans. -/

private def catalogImports : Array Import := #[
  { module := `Init }, { module := `Init, isMeta := true },
  { module := `VerifiedTalmud.Catalog }]

private def catalogData (name : Name) : IO (Option ModuleData) := do
  let path ← findOLean name
  if ← (OLeanLevel.server.adjustFileName path).pathExists then return none
  let parts ← readModuleDataParts #[path]
  let some (data, _) := parts[0]? | throw (IO.userError s!"no module data for {name}")
  if parts.size != 1 || data.imports != catalogImports then return none
  return some data

private def checkOne (base : Kernel.Environment) (data : ModuleData) : IO Unit := do
  if data.constNames.size != data.constants.size then
    throw (IO.userError "mismatched constant names and declarations")
  let mut cs := {}
  for name in data.constNames, decl in data.constants do
    cs := cs.insert name decl
  discard <| base.replay cs

unsafe def checkSelected : IO Unit := do
  let some path ← IO.getEnv "VERIFIED_REPLAY_NAMES"
    | throw (IO.userError "missing module list")
  let mut jobs := #[]
  let mut shared : Option Environment := none
  let mut count := 0
  for line in ← IO.FS.lines path do
    let name := line.trimAscii.toString.toName
    if name.getPrefix != `VerifiedTalmud then
      throw (IO.userError s!"unexpected module {name}")
    match ← catalogData name with
    | none => jobs := jobs.push (name, ← IO.asTask (replayFromImports name))
    | some data =>
      let env ← match shared with
        | some env => pure env
        | none => do
          let (_, s) ← importModulesCore data.imports |>.run
          finalizeImport s data.imports {} 0 false false (isModule := true)
      shared := some env
      count := count + 1
      jobs := jobs.push (name, ← IO.asTask (checkOne env.toKernelEnv data))
  for (name, job) in jobs do
    match job.get with
    | .ok _ => IO.println s!"replaying {name}"
    | .error e => throw (IO.userError s!"{name}: {e}")
  if let some env := shared then
    IO.println s!"shared Catalog imports for {count} modules"
    env.freeRegions

#eval checkSelected
