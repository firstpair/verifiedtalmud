import VerifiedTalmud.Catalog

namespace Talmud.SurplusOilPlans
open Catalog
set_option autoImplicit false

def uniform (p : Person) (h w s : Prop) := p=«shimon-bar-yochai» ∧ (h ∧ (w ↔ s))

theorem mixed (h w s : Prop) (x : uniform «shimon-bar-yochai» h w s) (a : w) : h ∧ s ∧ ¬(w → ¬s) := by
  unfold uniform at *
  grind

theorem independent (w s : Prop) (a : ¬(w ↔ s)) : ¬uniform «shimon-bar-yochai» True w s ∧ ¬uniform «shimon-bar-yochai» False w s := by
  unfold uniform at *
  grind

end Talmud.SurplusOilPlans
