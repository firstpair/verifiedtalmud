import LeanChecker

/-! Use the toolchain checker on an exact list of already resolved names.
Avoid recursively scanning the entire search path for every module. -/
unsafe def checkSelected : IO Unit := do
  let some path ← IO.getEnv "VERIFIED_REPLAY_NAMES"
    | throw (IO.userError "missing module list")
  let mut jobs := #[]
  for line in ← IO.FS.lines path do
    let name := line.trimAscii.toString.toName
    if name.getPrefix != `VerifiedTalmud then
      throw (IO.userError s!"unexpected module {name}")
    jobs := jobs.push (name, ← IO.asTask (replayFromImports name))
  for (name, job) in jobs do
    match job.get with
    | .ok _ => IO.println s!"replaying {name}"
    | .error e => throw (IO.userError s!"{name}: {e}")

#eval checkSelected
