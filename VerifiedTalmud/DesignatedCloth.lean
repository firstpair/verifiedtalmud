import VerifiedTalmud.Catalog

namespace Talmud.DesignatedCloth
open Catalog
set_option autoImplicit false

def blocked (p : Person) (d u : Prop) := p=«rav-chisda» ∧ d ∧ u ∨ p=«abaye» ∧ d

theorem contrast (d u : Prop) : blocked «abaye» d u ∧ ¬blocked «rav-chisda» d u ↔ d ∧ ¬u := by
  have distinct : «rav-chisda» ≠ «abaye» := by decide
  unfold blocked at *
  grind

theorem use (d u : Prop) (h : blocked «abaye» d u) : blocked «rav-chisda» d True ∧ (blocked «rav-chisda» d u ↔ u) := by
  have distinct : «rav-chisda» ≠ «abaye» := by decide
  unfold blocked at *
  grind

end Talmud.DesignatedCloth
