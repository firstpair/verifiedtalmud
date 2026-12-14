import VerifiedTalmud.Catalog

namespace Talmud.ReturningGravy
open Catalog

/- SOURCE: Pesachim 76a:1–3.
MODELING: Read Rav and Shmuel as assigning the decisive heat to the upper and lower layer respectively. Isolate this step from any secondary rules about contact. -/

def upper (p : Person) (topHot : Prop) (stillHot : Prop) := p=rav ∧ (stillHot ↔ topHot)

def lower (p : Person) (baseHot : Prop) (stillHot : Prop) := p=«shmuel-(amora)» ∧ (stillHot ↔ baseHot)

theorem compatibleDiagnosis (topHot : Prop) (baseHot : Prop) (stillHot : Prop) : upper rav topHot stillHot → (lower «shmuel-(amora)» baseHot stillHot ↔ (topHot ↔ baseHot)) := by
  unfold upper lower at *
  grind

theorem requiredRevision (topHot : Prop) (stillHot : Prop) : topHot → stillHot → ¬lower «shmuel-(amora)» False stillHot ∧ lower «shmuel-(amora)» True stillHot ∧ upper rav topHot stillHot := by
  unfold upper lower at *
  grind

end Talmud.ReturningGravy
