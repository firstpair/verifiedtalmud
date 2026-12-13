import VerifiedTalmud.Catalog

namespace Talmud.CourtyardPlanks
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 1:6:4.
MODELING: Use Yose ben Abun’s two-plank formulation. Measure the respective sides in handbreadths. Do not combine excess on one with a deficiency on the other. -/

def sideRule (p : Person) (leftSide : Nat) (rightSide : Nat) := p=«rebbi-yose-b-rebbu-abun» ∧ leftSide≥4 ∧ rightSide≥4

theorem minimalTotal (leftSide : Nat) (rightSide : Nat) : leftSide+rightSide=8 → (sideRule «rebbi-yose-b-rebbu-abun» leftSide rightSide ↔ leftSide=4 ∧ rightSide=4) := by
  unfold sideRule at *
  grind

theorem feasibleLeftPortion (leftSide : Nat) (rightSide : Nat) (total : Nat) : leftSide+rightSide=total → (sideRule «rebbi-yose-b-rebbu-abun» leftSide rightSide ↔ 4≤leftSide ∧ leftSide+4≤total) := by
  unfold sideRule at *
  grind

end Talmud.CourtyardPlanks
