import VerifiedTalmud.Catalog

namespace Talmud.PartialIntent
open Catalog
set_option autoImplicit false

def eligible (p : Person) (elsewhere : Bool) (intendMore : Option Bool) :=
  (elsewhere = false ∨ p = «rabbi-meir») ∧ intendMore.getD true = true

theorem difference (site : Bool) (plan : Option Bool) :
    eligible «rabbi-meir» site plan ∧
    ¬(site = false ∧ plan.getD true = true) ↔ site = true ∧ plan ≠ some false := by
  cases site <;> cases plan <;> simp [eligible] <;> grind

theorem silence (site : Bool) :
    eligible «rabbi-meir» site none ∧ eligible «rabbi-meir» site (some true) ∧
    ¬eligible «rabbi-meir» site (some false) := by
  simp [eligible]

end Talmud.PartialIntent
