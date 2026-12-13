import VerifiedTalmud.Catalog

namespace Talmud.CityDitch
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 5:1:11.
MODELING: Read כאילו מלא as deemed filled, not an inquiry into actual fill as suggested by English. Use inclusive minimum dimensions. -/

def closed (p : Person) (depth : Nat) (width : Nat) := p=«rav-yehudah-b-yechezkel» ∧ depth≥10 ∧ width≥4

theorem depthLoss (depth : Nat) (width : Nat) (fill : Nat) : closed «rav-yehudah-b-yechezkel» depth width → (¬closed «rav-yehudah-b-yechezkel» (depth-fill) width ↔ depth-10<fill) := by
  unfold closed at *
  grind

theorem widthBoundary (depth : Nat) (width : Nat) : ¬closed «rav-yehudah-b-yechezkel» depth width ∧ closed «rav-yehudah-b-yechezkel» depth (width+1) ↔ depth≥10 ∧ width=3 := by
  unfold closed at *
  grind

end Talmud.CityDitch
