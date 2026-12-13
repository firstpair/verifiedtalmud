import VerifiedTalmud.Catalog

namespace Talmud.ExaminationPermission
open Catalog

/- SOURCE: Bekhorot 25a:14–15.
MODELING: Rabbi Yirmeyah cites instructions to present the blemish as evidence for prior permission. Assume prior permission implies retrospective acceptance. -/

def evidence (p : Person) (initial : Prop) (proof : Prop) := p=«rabbi-yirmeyah» ∧ (proof → initial)

def weaker (initial : Prop) (retrospective : Prop) := retrospective ∧ ¬initial

theorem rejectingRetrospectiveOnly (initial : Prop) (retrospective : Prop) (proof : Prop) : evidence «rabbi-yirmeyah» initial proof → proof → ¬weaker initial retrospective := by
  unfold evidence weaker at *
  grind

theorem twoStages (initial : Prop) (retrospective : Prop) (proof : Prop) : evidence «rabbi-yirmeyah» initial proof → (initial → retrospective) → ¬retrospective → ¬proof ∧ ¬initial := by
  unfold evidence at *
  grind

end Talmud.ExaminationPermission
