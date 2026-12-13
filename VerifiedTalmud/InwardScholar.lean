import VerifiedTalmud.Catalog

namespace Talmud.InwardScholar
open Catalog

/- SOURCE: Yoma 72b:9.
MODELING: Model Rava’s comparison as a necessary criterion, using binary assessments for the two sides. -/

def criterion (p : Person) (inner : Prop) (outer : Prop) (recognized : Prop) := p=rava ∧ (¬(inner ↔ outer) → ¬recognized)

theorem necessaryAgreement (inner : Prop) (outer : Prop) (recognized : Prop) : criterion rava inner outer recognized → recognized → outer → inner := by
  unfold criterion at *
  grind

theorem noSufficiency  : criterion rava True True False ∧ criterion rava True True True := by
  unfold criterion at *
  grind

end Talmud.InwardScholar
