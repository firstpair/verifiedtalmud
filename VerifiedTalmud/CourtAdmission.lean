import VerifiedTalmud.Catalog

namespace Talmud.CourtAdmission
open Catalog
set_option autoImplicit false

def exemption (p : Person) (c a : Prop) := p=«rav-huna» ∧ (c ∧ a)

theorem scope (c a : Prop) (x : a) : (¬exemption «rav-huna» c a ↔ ¬c) ∧ exemption «rav-huna» True a := by
  unfold exemption at *
  grind

theorem limits (c : Prop) : (exemption «rav-huna» c True ∧ ¬exemption «rav-huna» c False) ↔ c := by
  unfold exemption at *
  grind

end Talmud.CourtAdmission
