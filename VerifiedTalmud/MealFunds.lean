import VerifiedTalmud.Catalog

namespace Talmud.MealFunds
open Catalog
set_option autoImplicit false

def combined (p : Person) (f m w : Prop) := p=«rav-huna» ∧ (f ∧ m ∧ w)

theorem revision (f m : Prop) : (combined «rav-huna» f m True ∧ ¬ combined «rav-huna» f m False) ↔ f ∧ m := by
  unfold combined at *
  grind

theorem interest (f m w : Prop) : ((f ∨ m) ∧ w ∧ ¬ combined «rav-huna» f m w) ↔ w ∧ (f ↔ ¬m) := by
  unfold combined at *
  grind

end Talmud.MealFunds
