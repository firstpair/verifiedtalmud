import VerifiedTalmud.Catalog

namespace Talmud.DesignationCloth
open Catalog

/- SOURCE: Sanhedrin 48a:5–6.
MODELING: Compare Hisda’s two prerequisites for restricting use of the cloth with Abaye’s designation test. -/

def designationCloth (p : Person) (designated : Prop) (used : Prop) :=
 (p=«rav-chisda» ∧ (designated ∧ used)) ∨ (p=abaye ∧ (designated))

theorem contrast (designated : Prop) (used : Prop) : designationCloth abaye designated used ∧ ¬designationCloth «rav-chisda» designated used ↔ designated ∧ ¬used := by
  have ne : «rav-chisda» ≠ abaye := by decide
  unfold designationCloth; grind

theorem intersection (designated : Prop) (used : Prop) : ¬designated → ¬designationCloth «rav-chisda» designated used ∧ ¬designationCloth abaye designated used := by
  have ne : «rav-chisda» ≠ abaye := by decide
  unfold designationCloth; grind

end Talmud.DesignationCloth
