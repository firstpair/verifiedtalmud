import VerifiedTalmud.Catalog

namespace Talmud.DemaiAvailability
open Catalog
set_option autoImplicit false

def potential (p : Person) (h c r : Prop) := p=«rav-huna» ∧ h ∧ (c ∨ r)

theorem route (h c r : Prop) : potential «rav-huna» h c r ∧ ¬potential «rav-huna» h c False ↔ h ∧ ¬c ∧ r := by
  unfold potential at *
  grind

theorem school (c r : Prop) : potential «rav-huna» True c r ∧ ¬potential «rav-huna» False c r ↔ c ∨ r := by
  unfold potential at *
  grind

end Talmud.DemaiAvailability
