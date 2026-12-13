import VerifiedTalmud.Catalog

namespace Talmud.SecondDayGood
open Catalog
set_option autoImplicit false

def approval (p : Person) (d g : Prop) := p=«rabbi-elazar-b-pedat» ∧ (¬d ∧ g)

theorem later (d g : Prop) (x : approval «rabbi-elazar-b-pedat» d g) : ¬(¬d → ¬g) ∧ ¬(g → d) := by
  unfold approval at *
  grind

theorem scope (d g : Prop) (r : Prop) (x : approval «rabbi-elazar-b-pedat» d g) (y : g → d ∨ r) : r ∧ ¬(r → d) := by
  unfold approval at *
  grind

end Talmud.SecondDayGood
