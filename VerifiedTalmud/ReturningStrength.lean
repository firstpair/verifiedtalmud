import VerifiedTalmud.Catalog

namespace Talmud.ReturningStrength
open Catalog
set_option autoImplicit false

def reports (p : Person) (r s : Prop) := p=«rava» ∧ r ∧ ¬s

theorem reconcile (r s : Prop) (h : reports «rava» r s) : ¬(r ↔ s) ∧ ¬reports «rava» s r := by
  unfold reports at *
  grind

theorem same (r s : Prop) : (reports «rava» r s ∨ reports «rava» s r) ↔ ¬(r ↔ s) := by
  unfold reports at *
  grind

end Talmud.ReturningStrength
