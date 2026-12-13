import VerifiedTalmud.Catalog

namespace Talmud.WorshippedOwnership
open Catalog
set_option autoImplicit false

def tentative (p : Person) (f : Prop) := p=«rabbi-meir» ∧ (f)

theorem conflict (o f : Prop) (a : tentative «rabbi-meir» f) : (¬(f ↔ o) ↔ ¬o) := by
  unfold tentative at *
  grind

theorem domain (o f : Prop) (a : tentative «rabbi-meir» f) (d : Prop) (b : d ↔ o) : (¬d ∧ f ↔ ¬o) ∧ (d → f) := by
  unfold tentative at *
  grind

end Talmud.WorshippedOwnership
