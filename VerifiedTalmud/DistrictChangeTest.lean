import VerifiedTalmud.Catalog

namespace Talmud.DistrictChangeTest
open Catalog

/- SOURCE: Jerusalem Talmud Gittin 1:1:11.
MODELING: Compare a pure current-boundary rule with the explicit exemptions for division and merger. A stable interdistrict case is left unspecified. -/

def changed (onceSame : Prop) (nowSame : Prop) := (onceSame ↔ ¬nowSame)

def currentOnly (nowSame : Prop) := ¬nowSame

theorem falsePositive (onceSame : Prop) (nowSame : Prop) : changed onceSame nowSame ∧ currentOnly nowSame ↔ onceSame ∧ ¬nowSame := by
  unfold changed currentOnly at *
  grind

theorem historicalSymmetry (onceSame : Prop) (nowSame : Prop) : changed onceSame nowSame → changed nowSame onceSame ∧ (currentOnly nowSame ↔ ¬currentOnly onceSame) := by
  unfold changed currentOnly at *
  grind

end Talmud.DistrictChangeTest
