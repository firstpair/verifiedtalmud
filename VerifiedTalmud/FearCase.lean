import VerifiedTalmud.Catalog

namespace Talmud.FearCase
open Catalog
set_option autoImplicit false

def verdict (p : Person) (l c : Prop) := p=«abaye» ∧ l ∧ c ∨ p=«rava» ∧ ¬l ∧ ¬c

theorem rejection (l c : Prop) (h : verdict «abaye» l c ∨ verdict «rava» l c) : (l ↔ c) ∧ (¬c ↔ verdict «rava» l c) := by
  have distinct : «abaye» ≠ «rava» := by decide
  unfold verdict at *
  grind

theorem missing (l c : Prop) : (¬verdict «abaye» l c ∧ ¬verdict «rava» l c) ↔ (l ↔ ¬c) := by
  have distinct : «abaye» ≠ «rava» := by decide
  unfold verdict at *
  grind

end Talmud.FearCase
