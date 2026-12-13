import VerifiedTalmud.Catalog

namespace Talmud.ForestIncome
open Catalog
set_option autoImplicit false

def fruit (p : Person) (w f s : Prop) := p=«king-solomon» ∧ ((w ∧ f → s))

theorem failure (w f s : Prop) (h : fruit «king-solomon» w f s) (x : ¬s) : (w → ¬f) ∧ (f → ¬w) := by
  unfold fruit at *
  grind

theorem season (w f : Prop) : (fruit «king-solomon» w f True ∧ fruit «king-solomon» w f False) ↔ ¬(w ∧ f) := by
  unfold fruit at *
  grind

end Talmud.ForestIncome
