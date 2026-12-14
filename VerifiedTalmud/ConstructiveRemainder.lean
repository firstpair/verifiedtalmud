import VerifiedTalmud.Catalog

namespace Talmud.ConstructiveRemainder
open Catalog
set_option autoImplicit false

def benefit (p : Person) (d e r : Prop) := p=«rabbi-akiva» ∧ (d ∨ e ∨ r)

theorem special (d e r : Prop) (x : ¬d) (y : ¬r) : (benefit «rabbi-akiva» d e r ↔ e) ∧ ¬benefit «rabbi-akiva» d False r := by
  unfold benefit at *
  grind

theorem extra (d e r : Prop) : (benefit «rabbi-akiva» d e r ∧ ¬benefit «rabbi-akiva» d False r) ↔ e ∧ ¬d ∧ ¬r := by
  unfold benefit at *
  grind

end Talmud.ConstructiveRemainder
