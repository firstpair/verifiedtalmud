import VerifiedTalmud.Catalog

namespace Talmud.SimultaneousCases
open Catalog
set_option autoImplicit false

def bar (p : Person) (t d : Prop) := p=«rav-chisda» ∧ t ∧ d

theorem scope (t d : Prop) (a : t) : ¬bar «rav-chisda» t d ↔ ¬d := by
  unfold bar at *
  grind

theorem alone (t d : Prop) : t ∧ ¬bar «rav-chisda» t d ↔ t ∧ ¬d := by
  unfold bar at *
  grind

end Talmud.SimultaneousCases
