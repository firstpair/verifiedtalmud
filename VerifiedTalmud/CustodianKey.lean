import VerifiedTalmud.Catalog

namespace Talmud.CustodianKey
open Catalog
set_option autoImplicit false

def compatible (p : Person) (k a : Prop) := p=«abaye» ∧ (k → ¬a)

theorem failure (k a : Prop) : ¬compatible «abaye» k a ↔ k ∧ a := by
  unfold compatible at *
  grind

theorem independent (a : Prop) : (compatible «abaye» False a ∧ compatible «abaye» True False) ∧ (compatible «abaye» True a ↔ ¬a) := by
  unfold compatible at *
  grind

end Talmud.CustodianKey
