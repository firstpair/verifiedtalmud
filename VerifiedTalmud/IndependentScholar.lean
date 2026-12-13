import VerifiedTalmud.Catalog

namespace Talmud.IndependentScholar
open Catalog
set_option autoImplicit false

def blessing (p : Person) (r s t a : Prop) := p=«rav-chisda» ∧ r ∧ s ∧ t ∧ a

theorem missing (r s t a : Prop) (h : r ∧ s) : ¬blessing «rav-chisda» r s t a ↔ ¬t ∨ ¬a := by
  unfold blessing at *
  grind

theorem loss (r s t a : Prop) (h : blessing «rav-chisda» r s t a) : a ∧ t ∧ ¬blessing «rav-chisda» r s False a ∧ ¬blessing «rav-chisda» r s t False := by
  unfold blessing at *
  grind

end Talmud.IndependentScholar
