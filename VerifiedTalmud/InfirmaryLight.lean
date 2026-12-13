import VerifiedTalmud.Catalog

namespace Talmud.InfirmaryLight
open Catalog
set_option autoImplicit false

def lighting (p : Person) (a b k : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ((a ∨ b) ∧ (b → k))

theorem reading (a b k : Prop) (h : ¬(a ∧ b)) : (lighting «rabbi-yochanan-b-napacha» a b k ∧ ¬k) ↔ a ∧ ¬k := by
  unfold lighting at *
  grind

theorem globalRestriction (a b : Prop) : (lighting «rabbi-yochanan-b-napacha» a b True ∧ ¬ lighting «rabbi-yochanan-b-napacha» a b False) ↔ b := by
  unfold lighting at *
  grind

end Talmud.InfirmaryLight
