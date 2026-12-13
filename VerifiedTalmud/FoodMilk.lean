import VerifiedTalmud.Catalog

namespace Talmud.FoodMilk
open Catalog
set_option autoImplicit false

def susceptible (p : Person) (f d : Prop) := p=«rav-chisda» ∧ (¬f ∨ d)

theorem needed (f d : Prop) (x : susceptible «rav-chisda» f d) : (¬d → ¬f) ∧ (f → d) := by
  unfold susceptible at *
  grind

theorem counterexample (d : Prop) : (susceptible «rav-chisda» True d ∧ susceptible «rav-chisda» False d) ↔ d := by
  unfold susceptible at *
  grind

end Talmud.FoodMilk
