import VerifiedTalmud.Catalog

namespace Talmud.WholeEvidence
open Catalog
set_option autoImplicit false

def obstacle (p : Person) (h a : Prop) := p=«rabbi-akiva» ∧ h ∨ a

theorem diagnostic (h a : Prop) : obstacle «rabbi-akiva» h a ∧ ¬a ↔ h ∧ ¬a := by
  unfold obstacle at *
  grind

theorem independent (a : Prop) : obstacle «rabbi-akiva» True a ∧ obstacle «rabbi-akiva» False a ↔ a := by
  unfold obstacle at *
  grind

end Talmud.WholeEvidence
