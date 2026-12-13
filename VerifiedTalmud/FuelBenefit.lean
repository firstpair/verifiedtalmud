import VerifiedTalmud.Catalog

namespace Talmud.FuelBenefit
open Catalog
set_option autoImplicit false

def value (p : Person) (e f v : Prop) := p=«rabbi-elazar-hisma» ∧ ((v ↔ e ∨ f))

theorem counterexample (e f v : Prop) (x : value «rabbi-elazar-hisma» e f v) (q : ¬e ∧ v) : f ∧ ¬(v → e) := by
  unfold value at *
  grind

theorem separate (e : Prop) : (value «rabbi-elazar-hisma» e True True ∧ value «rabbi-elazar-hisma» e False False) ↔ ¬e := by
  unfold value at *
  grind

end Talmud.FuelBenefit
