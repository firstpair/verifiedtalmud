import VerifiedTalmud.Catalog

namespace Talmud.BitterHerbFilters
open Catalog
set_option autoImplicit false

def candidate (p : Person) (g s m : Prop) := p=«abaye» ∧ (g ∧ s ∧ m)

theorem last (g s m : Prop) (h : g ∧ s) : (candidate «abaye» g s m ↔ m) ∧ ¬candidate «abaye» g s False := by
  unfold candidate at *
  grind

theorem progress : ¬candidate «abaye» False False False ∧ ¬candidate «abaye» True False True ∧ ¬candidate «abaye» True True False := by
  unfold candidate at *
  grind

end Talmud.BitterHerbFilters
