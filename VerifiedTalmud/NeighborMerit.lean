import VerifiedTalmud.Catalog

namespace Talmud.NeighborMerit
open Catalog
set_option autoImplicit false

def reports (p : Person) (f s n : Prop) := (p=«rav» ∧ ¬f ∨ p=«rav-huna» ∧ f) ∧ (s ∨ n) ∧ ¬s

theorem shift (f s n : Prop) (h : reports «rav» f s n ∨ reports «rav-huna» f s n) : (f ↔ reports «rav-huna» f s n) ∧ n := by
  have distinct : «rav» ≠ «rav-huna» := by decide
  unfold reports at *
  grind

theorem ambiguous (s n : Prop) (h : reports «rav» False s n) : reports «rav-huna» True s n ∧ ¬reports «rav-huna» False s n := by
  have distinct : «rav» ≠ «rav-huna» := by decide
  unfold reports at *
  grind

end Talmud.NeighborMerit
