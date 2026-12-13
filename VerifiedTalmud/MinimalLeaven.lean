import VerifiedTalmud.Catalog

namespace Talmud.MinimalLeaven
open Catalog
set_option autoImplicit false

def bar (p : Person) (f s : Prop) := p=«rav» ∧ (f ∨ s)

theorem season (s : Prop) : (bar «rav» True s ∧ ¬bar «rav» False s) ↔ ¬s := by
  unfold bar at *
  grind

theorem kind (f : Prop) : (bar «rav» f True ↔ bar «rav» f False) ↔ f := by
  unfold bar at *
  grind

end Talmud.MinimalLeaven
