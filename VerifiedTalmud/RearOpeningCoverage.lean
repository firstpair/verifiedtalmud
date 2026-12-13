import VerifiedTalmud.Catalog

namespace Talmud.RearOpeningCoverage
open Catalog

/- SOURCE: Zevachim 55b:10–11.
MODELING: Track the supplementary rear opening Rav reports and the preceding corner answer as two independent coverage conditions. Other locations are assumed covered. -/

def rear (p : Person) (rearVisible : Prop) (extraOpening : Prop) := p=rav ∧ (rearVisible ∨ extraOpening)

def completeCoverage (sideVisible : Prop) (rearVisible : Prop) (extraOpening : Prop) := sideVisible ∧ (rearVisible ∨ extraOpening)

theorem neededAddition (sideVisible : Prop) (rearVisible : Prop) : completeCoverage sideVisible rearVisible True ∧ ¬completeCoverage sideVisible rearVisible False ↔ sideVisible ∧ ¬rearVisible := by
  unfold completeCoverage at *
  grind

theorem remainingFailure (sideVisible : Prop) (rearVisible : Prop) (extraOpening : Prop) : extraOpening → rear rav rearVisible extraOpening ∧ (¬completeCoverage sideVisible rearVisible extraOpening ↔ ¬sideVisible) := by
  unfold rear completeCoverage at *
  grind

end Talmud.RearOpeningCoverage
