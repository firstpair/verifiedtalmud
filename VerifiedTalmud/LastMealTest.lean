import VerifiedTalmud.Catalog

namespace Talmud.LastMealTest
open Catalog
set_option autoImplicit false

def cut (p : Person) (c s : Prop) := p=«abaye» ∧ ¬c ∨ p=«rava» ∧ ¬s

theorem divide (c s : Prop) : (cut «abaye» c s ∧ ¬cut «rava» c s) ↔ ¬c ∧ s := by
  have distinct : «abaye» ≠ «rava» := by decide
  unfold cut at *
  grind

theorem agreement (c s : Prop) : (cut «abaye» c s ↔ cut «rava» c s) ↔ (c ↔ s) := by
  have distinct : «abaye» ≠ «rava» := by decide
  unfold cut at *
  grind

end Talmud.LastMealTest
