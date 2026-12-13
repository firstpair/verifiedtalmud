import VerifiedTalmud.Catalog

namespace Talmud.CutIntent
open Catalog
set_option autoImplicit false

def intended (p : Person) (c i : Prop) := c ∧ (p=«abaye» ∨ p=«rava» ∧ i)

theorem dispute (c i : Prop) : (intended «abaye» c i ∧ ¬intended «rava» c i) ↔ c ∧ ¬i := by
  have distinct : «abaye» ≠ «rava» := by decide
  unfold intended at *
  grind

theorem lifting (i : Prop) : ¬intended «abaye» False i ∧ ¬intended «rava» False i ∧ (intended «rava» True i ↔ i) := by
  have distinct : «abaye» ≠ «rava» := by decide
  unfold intended at *
  grind

end Talmud.CutIntent
