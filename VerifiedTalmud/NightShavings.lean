import VerifiedTalmud.Catalog

namespace Talmud.NightShavings
open Catalog
set_option autoImplicit false

def abstains (p : Person) (w s : Prop) := p=«rav-mordekhai» ∧ (w ∨ s)

theorem hidden (w : Prop) : (abstains «rav-mordekhai» w True ∧ abstains «rav-mordekhai» w False) ↔ w := by
  unfold abstains at *
  grind

theorem distinguish (w s : Prop) : (abstains «rav-mordekhai» w s ∧ ¬ abstains «rav-mordekhai» w False) ↔ ¬w ∧ s := by
  unfold abstains at *
  grind

end Talmud.NightShavings
