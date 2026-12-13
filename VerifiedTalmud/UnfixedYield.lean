import VerifiedTalmud.Catalog

namespace Talmud.UnfixedYield
open Catalog
set_option autoImplicit false

def answer (p : Person) (f r : Prop) := (p=«rabbah-b-rav-huna» ∨ p=«rava») ∧ (¬f → ¬r)

theorem common (f r : Prop) (x : answer «rava» f r) (a : ¬f) : answer «rabbah-b-rav-huna» f r ∧ ¬r := by
  have distinct : «rabbah-b-rav-huna» ≠ «rava» := by decide
  unfold answer at *
  grind

theorem scope (f : Prop) : answer «rava» f True ∧ answer «rava» f False ↔ f := by
  have distinct : «rabbah-b-rav-huna» ≠ «rava» := by decide
  unfold answer at *
  grind

end Talmud.UnfixedYield
