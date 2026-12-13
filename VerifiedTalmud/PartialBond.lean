import VerifiedTalmud.Catalog

namespace Talmud.PartialBond
open Catalog
set_option autoImplicit false

def limited (p : Person) (d g : Prop) := p=«rabbi-elazar-b-pedat» ∧ d ∧ ¬g

theorem exclude (d g : Prop) (h : limited «rabbi-elazar-b-pedat» d g) : ¬(d → g) ∧ ¬(d ↔ g) := by
  unfold limited at *
  grind

theorem test (d g : Prop) (a : d) : ¬limited «rabbi-elazar-b-pedat» d g ↔ g := by
  unfold limited at *
  grind

end Talmud.PartialBond
