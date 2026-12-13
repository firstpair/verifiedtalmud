import VerifiedTalmud.Catalog

namespace Talmud.IndependentKin
open Catalog
set_option autoImplicit false

def remains (p : Person) (d i : Prop) := p=«rabbi-elazar-b-pedat» ∧ (¬d ∨ i)

theorem cause (i : Prop) : (remains «rabbi-elazar-b-pedat» False i ∧ ¬remains «rabbi-elazar-b-pedat» True i) ↔ ¬i := by
  unfold remains at *
  grind

theorem identify (d : Prop) : (remains «rabbi-elazar-b-pedat» d True ∧ ¬remains «rabbi-elazar-b-pedat» d False) ↔ d := by
  unfold remains at *
  grind

end Talmud.IndependentKin
