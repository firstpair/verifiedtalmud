import VerifiedTalmud.Catalog

namespace Talmud.ConcealedMatters
open Catalog

/- SOURCE: Jerusalem Talmud Chagigah 2:1:11.
MODELING: Test Ben Sira's positive and negative directives jointly. Do not preclude overlap by definition. -/

def norm (p : Person) (authorized : Prop) (hidden : Prop) (study : Prop) := p=«ben-sira» ∧ (authorized → study) ∧ (hidden → ¬study)

theorem boundary (authorized : Prop) (hidden : Prop) (study : Prop) : norm «ben-sira» authorized hidden study → authorized → ¬hidden := by
  unfold norm at *
  grind

theorem unsettledCases (authorized : Prop) (hidden : Prop) : norm «ben-sira» authorized hidden True ∧ norm «ben-sira» authorized hidden False ↔ ¬authorized ∧ ¬hidden := by
  unfold norm at *
  grind

end Talmud.ConcealedMatters
