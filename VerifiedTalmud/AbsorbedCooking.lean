import VerifiedTalmud.Catalog

namespace Talmud.AbsorbedCooking
open Catalog
set_option autoImplicit false

def requirement (p : Person) (a c b : Prop) := p=«rava» ∧ (a ∨ (c ∧ b))

theorem pour (b : Prop) : requirement «rava» True False b ∧ requirement «rava» True True b := by
  unfold requirement at *
  grind

theorem hidden (a c : Prop) : requirement «rava» a c True ∧ ¬requirement «rava» a c False ↔ ¬a ∧ c := by
  unfold requirement at *
  grind

end Talmud.AbsorbedCooking
