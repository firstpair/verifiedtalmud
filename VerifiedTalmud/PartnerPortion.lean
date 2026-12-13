import VerifiedTalmud.Catalog

namespace Talmud.PartnerPortion
open Catalog
set_option autoImplicit false

def ground (p : Person) (s n i : Prop) := p=«rav-huna» ∧ (s ∧ n ∧ ¬i)

theorem contrast (s n : Prop) : (ground «rav-huna» s n False ∧ ¬ground «rav-huna» s n True) ↔ s ∧ n := by
  unfold ground at *
  grind

theorem limit (s n i : Prop) (x : ground «rav-huna» s n i) : ¬ground «rav-huna» s (¬n) i ∧ ¬ground «rav-huna» s n (¬i) := by
  unfold ground at *
  grind

end Talmud.PartnerPortion
