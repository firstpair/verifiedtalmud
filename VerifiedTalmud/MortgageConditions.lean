import VerifiedTalmud.Catalog

namespace Talmud.MortgageConditions
open Catalog
set_option autoImplicit false

def ordinary (p : Person) (s d : Prop) := p=«rava» ∧ (d ∧ ¬s)

theorem scholar (s : Prop) : ¬ordinary «rava» s False ∧ (ordinary «rava» s True ↔ ¬s) := by
  unfold ordinary at *
  grind

theorem distinguish (d : Prop) : (ordinary «rava» False d ∧ ¬ordinary «rava» True d) ↔ d := by
  unfold ordinary at *
  grind

end Talmud.MortgageConditions
