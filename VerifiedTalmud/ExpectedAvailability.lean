import VerifiedTalmud.Catalog

namespace Talmud.ExpectedAvailability
open Catalog
set_option autoImplicit false

def expected (p : Person) (a b c : Prop) := p=«rabbah-b-nachmani» ∧ (a ∧ b ∧ c)

theorem remaining (a b c : Prop) (x : a) : (¬ expected «rabbah-b-nachmani» a b c ↔ ¬b ∨ ¬c) ∧ (expected «rabbah-b-nachmani» a True c ↔ c) := by
  unfold expected at *
  grind

theorem last (a b : Prop) : (expected «rabbah-b-nachmani» a b True ∧ ¬ expected «rabbah-b-nachmani» a b False) ↔ a ∧ b := by
  unfold expected at *
  grind

end Talmud.ExpectedAvailability
