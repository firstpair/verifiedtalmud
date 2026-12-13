import VerifiedTalmud.Catalog

namespace Talmud.UnevenHouses
open Catalog

/- SOURCE: Eruvin 85b:7–8.
MODELING: Model Rava's answer to the attempted inference from Rav's ruling through a separate concern attached to differing heights. Limit the test to these two grounds. -/

def reason (p : Person) (unequal : Prop) (airBlock : Prop) (barred : Prop) := p=rava ∧ (barred ↔ unequal ∨ airBlock)

def failedInference (p : Person) (airBlock : Prop) (barred : Prop) := p=rav ∧ barred ∧ ¬airBlock

theorem alternativeGround (unequal : Prop) (airBlock : Prop) (barred : Prop) : reason rava unequal airBlock barred → (failedInference rav airBlock barred ↔ unequal ∧ ¬airBlock) := by
  unfold reason failedInference at *
  grind

theorem separatingConfiguration (unequal : Prop) (airBlock : Prop) (barred : Prop) : reason rava unequal airBlock barred → ¬unequal → (barred ↔ airBlock) := by
  unfold reason at *
  grind

end Talmud.UnevenHouses
