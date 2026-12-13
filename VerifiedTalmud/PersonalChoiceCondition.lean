import VerifiedTalmud.Catalog

namespace Talmud.PersonalChoiceCondition
open Catalog

/- SOURCE: Kiddushin 81b:15.
MODELING: Take the report in Rav's or Rabbi Elazar's name as two necessary conditions on a father's arranging a betrothal. Choice concerns the named individual. No sufficiency for legal validity is asserted. -/

def condition (mature : Prop) (chooses : Prop) (arranged : Prop) := arranged → mature ∧ chooses

def ageOnly (mature : Prop) (arranged : Prop) := arranged → mature

theorem missingAssent (mature : Prop) (chooses : Prop) (arranged : Prop) : ageOnly mature arranged ∧ ¬condition mature chooses arranged ↔ arranged ∧ mature ∧ ¬chooses := by
  unfold condition ageOnly at *
  grind

theorem jointPrerequisite (mature : Prop) (chooses : Prop) : condition mature chooses True ∧ condition mature chooses False ↔ mature ∧ chooses := by
  unfold condition at *
  grind

end Talmud.PersonalChoiceCondition
