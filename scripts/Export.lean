import Lean
import VerifiedTalmud

/-!
Read one fully qualified name per line. Resolve in the freshly built import
root, never by parsing proof text or interpolating metadata into Lean source.
Only the three ordinary foundations accepted in Lean proofs are allowed.
-/

open Lean

run_cmd Lean.Elab.Command.liftTermElabM do
  let some file ← IO.getEnv "VERIFIED_TALMUD_NAMES"
    | throwError "run via scripts/export.py"
  for line in ← IO.FS.lines file do
    let name := line.trimAscii.toString.toName
    let .thmInfo info ← getConstInfo name
      | throwError "{name} is not a theorem"
    let some mod ← findModuleOf? name
      | throwError "missing module for {name}"
    unless (`VerifiedTalmud).isPrefixOf mod do
      throwError "{name} is external to VerifiedTalmud"
    let deps ← collectAxioms name
    for dep in deps do
      unless #[``propext, ``Quot.sound, ``Classical.choice].contains dep do
        throwError "{name} depends on {dep}"
    let some decl ← findDeclarationRanges? name
      | throwError "missing source range for {name}"
    -- Inspect the kernel type itself, independent of editorial links and pretty printing.
    let mut direct : Array String := #[]
    for c in info.type.getUsedConstants do
      if (`Talmud.Person).isPrefixOf c || (`Talmud.Catalog).isPrefixOf c then
        if let .defnInfo d ← getConstInfo c then
          if d.type.isConstOf ``Talmud.Person then
            if let some (Lean.Expr.lit (Lean.Literal.strVal slug)) := (d.value.getAppArgs[0]? : Option Expr) then
              direct := direct.push slug
    let r := decl.range
    let type := (← Meta.ppExpr info.type).pretty
    IO.println (Json.mkObj [
      ("theorem", toJson name.toString),
      ("type", toJson type),
      ("module", toJson mod.toString),
      ("direct", toJson direct),
      ("start", toJson [r.pos.line, r.pos.column]),
      ("end", toJson [r.endPos.line, r.endPos.column])
    ]).compress
