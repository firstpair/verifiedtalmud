import VerifiedTalmud.Catalog

namespace Talmud.ContinuingFire
open Catalog
set_option autoImplicit false

def bar (p : Person) (a c s : Prop) := p=«rav-chisda» ∧ (a ∨ c ∧ s)

theorem automatic (c s : Prop) : bar «rav-chisda» False c s ↔ c ∧ s := by
  unfold bar at *
  grind

theorem separate (a c : Prop) : (bar «rav-chisda» a c True ∧ ¬ bar «rav-chisda» a c False) ↔ c ∧ ¬a := by
  unfold bar at *
  grind

end Talmud.ContinuingFire
