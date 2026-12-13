import VerifiedTalmud.Catalog

namespace Talmud.RoofDust
open Catalog
set_option autoImplicit false

def ruling (p : Person) (d a : Prop) := p=«rav-chisda» ∧ ((d → a) ∧ (¬d → ¬a))

theorem ordered (a b : Prop) (h : ruling «rav-chisda» False a) (k : ruling «rav-chisda» True b) : (a → b) ∧ ¬(b → a) := by
  unfold ruling at *
  grind

theorem incompatible (a b : Prop) (h : ruling «rav-chisda» False a) (k : ruling «rav-chisda» True b) : ¬∃ d : Prop, ruling «rav-chisda» d a ∧ ruling «rav-chisda» d b := by
  unfold ruling at *
  grind

end Talmud.RoofDust
