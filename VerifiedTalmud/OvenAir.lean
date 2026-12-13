import VerifiedTalmud.Catalog

namespace Talmud.OvenAir
open Catalog

/- SOURCE: Niddah 17a:22–23.
MODELING: Abaye distinguishes contact with part of a mass of snow from exposure throughout the airspace of an impure earthenware oven. Count exposed portions of a fixed nonempty partition. -/

def ovenAir (p : Person) (touched : Nat) (total : Nat) (oven : Prop) := p=abaye ∧ (touched<total ∧ (oven ∨ total≤touched))

theorem criterion (touched : Nat) (total : Nat) (oven : Prop) : ovenAir abaye touched total oven ↔ touched<total ∧ oven := by
  unfold ovenAir at *
  grind

theorem consequence (total : Nat) (oven : Prop) : ovenAir abaye 0 total oven ↔ 0<total ∧ oven := by
  unfold ovenAir at *
  grind

end Talmud.OvenAir
