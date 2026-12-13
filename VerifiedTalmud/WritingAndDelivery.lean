import VerifiedTalmud.Catalog

namespace Talmud.WritingAndDelivery
open Catalog

/- SOURCE: Chullin 75b:16.
MODELING: Hold a direction to write the document fixed. Compare the enlarged travel list with Rabbi Shimon Shezuri's additional case of dangerous illness for delivery as well. -/

def travel (detained : Prop) (sailing : Prop) (caravan : Prop) := detained ∨ sailing ∨ caravan

def expanded (p : Person) (detained : Prop) (sailing : Prop) (caravan : Prop) (danger : Prop) := p=«rabbi-shimon-shezuri» ∧ (detained ∨ sailing ∨ caravan ∨ danger)

theorem newlyAdmittedCase (detained : Prop) (sailing : Prop) (caravan : Prop) (danger : Prop) : expanded «rabbi-shimon-shezuri» detained sailing caravan danger ∧ ¬travel detained sailing caravan ↔ danger ∧ ¬detained ∧ ¬sailing ∧ ¬caravan := by
  unfold travel expanded at *
  grind

theorem effectOfTheTravelAdditions (detained : Prop) (sailing : Prop) (caravan : Prop) (danger : Prop) : expanded «rabbi-shimon-shezuri» detained sailing caravan danger ∧ ¬expanded «rabbi-shimon-shezuri» detained False False danger ↔ (sailing ∨ caravan) ∧ ¬detained ∧ ¬danger := by
  unfold expanded at *
  grind

end Talmud.WritingAndDelivery
