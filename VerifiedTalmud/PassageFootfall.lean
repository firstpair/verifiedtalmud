import VerifiedTalmud.Catalog

namespace Talmud.PassageFootfall
open Catalog
set_option autoImplicit false

def outer (p : Person) (i o a : Prop) := p=«rabbi-akiva» ∧ (i ∧ o ∧ ¬a)

theorem disagreement (i o : Prop) : (outer «rabbi-akiva» i o False ∧ ¬outer «rabbi-akiva» i o True) ↔ i ∧ o := by
  unfold outer at *
  grind

theorem asymmetric (i o a : Prop) (h : outer «rabbi-akiva» i o a) : i ∧ ¬outer «rabbi-akiva» False o a ∧ ¬a := by
  unfold outer at *
  grind

end Talmud.PassageFootfall
