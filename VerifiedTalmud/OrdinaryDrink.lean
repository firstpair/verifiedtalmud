import VerifiedTalmud.Catalog

namespace Talmud.OrdinaryDrink
open Catalog
set_option autoImplicit false

def ordinary (p : Person) (d e : Prop) := p=«rava» ∧ (d ∧ ¬e)

theorem exclusion (d e : Prop) : (¬ ordinary «rava» d e ∧ d) ↔ d ∧ e := by
  unfold ordinary at *
  grind

theorem distinct (d e : Prop) : (¬ ordinary «rava» d e ∧ ordinary «rava» True e) ↔ ¬d ∧ ¬e := by
  unfold ordinary at *
  grind

end Talmud.OrdinaryDrink
