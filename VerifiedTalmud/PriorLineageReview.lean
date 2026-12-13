import VerifiedTalmud.Catalog

namespace Talmud.PriorLineageReview
open Catalog

/- SOURCE: Kiddushin 76b:4.
MODELING: Compare the two accepted stopping points. Restrict platform to the Levitical case and use prior review as the stated reason not to repeat a lineage investigation. -/

def safeguards (altar : Prop) (platform : Prop) (priestReview : Prop) (leviteReview : Prop) := (altar → priestReview) ∧ (platform → leviteReview)

def prior (priestReview : Prop) (leviteReview : Prop) := priestReview ∨ leviteReview

theorem eitherStoppingPointSuffices (altar : Prop) (platform : Prop) (priestReview : Prop) (leviteReview : Prop) : safeguards altar platform priestReview leviteReview → altar ∨ platform → prior priestReview leviteReview := by
  unfold safeguards prior at *
  grind

theorem recoveringTheSource (altar : Prop) (platform : Prop) (priestReview : Prop) (leviteReview : Prop) : safeguards altar platform priestReview leviteReview → altar ∨ platform → ¬leviteReview → altar ∧ priestReview ∧ ¬platform := by
  unfold safeguards at *
  grind

end Talmud.PriorLineageReview
