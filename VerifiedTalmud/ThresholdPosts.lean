import VerifiedTalmud.Catalog

namespace Talmud.ThresholdPosts
open Catalog
set_option autoImplicit false

def area (p : Person) (b a : Prop) := p=«abaye» ∧ (a ↔ b) ∨ p=«rava» ∧ a

theorem dispute (b : Prop) : (area «abaye» b False ∧ area «rava» b True) ↔ ¬b := by
  have distinct : «abaye» ≠ «rava» := by decide
  unfold area at *
  grind

theorem constraint (b a : Prop) (x : area «abaye» b a) : (area «rava» b a ↔ b) ∧ (¬a → ¬b) := by
  have distinct : «abaye» ≠ «rava» := by decide
  unfold area at *
  grind

end Talmud.ThresholdPosts
