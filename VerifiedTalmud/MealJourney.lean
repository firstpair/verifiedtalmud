import VerifiedTalmud.Catalog

namespace Talmud.MealJourney
open Catalog
set_option autoImplicit false

def invitation (p : Person) (d : Nat) (b : Prop) := (p=«rav» ∨ p=«rav-huna») ∧ (d≤1 ∨ b ∧ d≤3)

theorem change (d : Nat) : (invitation «rav» d True ∧ ¬invitation «rav-huna» d False) ↔ 1<d ∧ d≤3 := by
  have distinct : «rav» ≠ «rav-huna» := by decide
  unfold invitation at *
  grind

theorem far (d : Nat) (b : Prop) (x : 1<d) (y : invitation «rav-huna» d b) : b ∧ invitation «rav» (d-1) False ↔ d=2 := by
  have distinct : «rav» ≠ «rav-huna» := by decide
  unfold invitation at *
  grind

end Talmud.MealJourney
