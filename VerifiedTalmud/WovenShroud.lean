import VerifiedTalmud.Catalog

namespace Talmud.WovenShroud
open Catalog
set_option autoImplicit false

def forbid (p : Person) (d u : Prop) := p=«abaye» ∧ (d ∨ u) ∨ p=«rava» ∧ u

theorem gap (d u : Prop) : forbid «abaye» d u ∧ ¬forbid «rava» d u ↔ d ∧ ¬u := by
  have distinct : «abaye» ≠ «rava» := by decide
  unfold forbid at *
  grind

theorem common (d u : Prop) : forbid «abaye» d u ∧ forbid «rava» d u ↔ u := by
  have distinct : «abaye» ≠ «rava» := by decide
  unfold forbid at *
  grind

end Talmud.WovenShroud
