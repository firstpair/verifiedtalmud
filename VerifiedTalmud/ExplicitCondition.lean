import VerifiedTalmud.Catalog

namespace Talmud.ExplicitCondition
open Catalog
set_option autoImplicit false

def both (p : Person) (n c : Prop) := p=«rav» ∧ n ∧ c

theorem conditional (n c : Prop) (a : n) : ¬both «rav» n c ↔ ¬c := by
  unfold both at *
  grind

theorem independent (n c : Prop) : both «rav» n c ↔ both «rav» True c ∧ both «rav» n True := by
  unfold both at *
  grind

end Talmud.ExplicitCondition
