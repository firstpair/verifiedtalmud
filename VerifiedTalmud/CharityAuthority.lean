import VerifiedTalmud.Catalog

namespace Talmud.CharityAuthority
open Catalog
set_option autoImplicit false

def pressure (p : Person) (c a : Prop) := p=«rav-nachman-b-yaakov» ∧ (c ∧ ¬a)

theorem means (c a : Prop) : (c ∧ ¬ pressure «rav-nachman-b-yaakov» c a) ↔ c ∧ a := by
  unfold pressure at *
  grind

theorem paired (a b : Prop) : (pressure «rav-nachman-b-yaakov» True a ↔ pressure «rav-nachman-b-yaakov» True b) ↔ (a ↔ b) := by
  unfold pressure at *
  grind

end Talmud.CharityAuthority
