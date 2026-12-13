import VerifiedTalmud.Catalog

namespace Talmud.ProportionalSheaf
open Catalog

/- SOURCE: Jerusalem Talmud Peah 6:1:8.
MODELING: Interpolate Jonah's comparison of a single exceptional sheaf to the ordinary size by a fourfold ratio. The two explicit field scales are one and two qab. -/

def ratio (p : Person) (ordinary : Nat) (large : Nat) := p=«rabbi-yonah» ∧ large=4*ordinary

theorem doublingTheField (ordinary : Nat) (large : Nat) : ratio «rabbi-yonah» (2*ordinary) (2*large) ↔ ratio «rabbi-yonah» ordinary large := by
  unfold ratio at *
  grind

theorem fixedThresholdFails (ordinary : Nat) (large : Nat) : ratio «rabbi-yonah» ordinary large → (ordinary=2 ↔ large=8) ∧ (large=4 ↔ ordinary=1) := by
  unfold ratio at *
  grind

end Talmud.ProportionalSheaf
