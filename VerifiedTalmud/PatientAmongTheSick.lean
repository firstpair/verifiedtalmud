import VerifiedTalmud.Catalog

namespace Talmud.PatientAmongTheSick
open Catalog

/- SOURCE: Shabbat 12b:1.
MODELING: Compare Yehuda's two coordinated objects of prayer with Yose's expressly embedded petition. Test the wording criterion rather than the efficacy of prayer. -/

def coordinated (p : Person) (patient : Prop) (community : Prop) := p=«rabbi-yehudah-b-ilai» ∧ patient ∧ community

def withinGroup (p : Person) (patient : Prop) (community : Prop) (included : Prop) := p=«rabbi-yose-b-chalafta» ∧ patient ∧ community ∧ included

theorem extraCondition (patient : Prop) (community : Prop) (included : Prop) : coordinated «rabbi-yehudah-b-ilai» patient community → (withinGroup «rabbi-yose-b-chalafta» patient community included ↔ included) := by
  unfold coordinated withinGroup at *
  grind

theorem asymmetricEntailment (patient : Prop) (community : Prop) (included : Prop) : withinGroup «rabbi-yose-b-chalafta» patient community included → coordinated «rabbi-yehudah-b-ilai» patient community ∧ coordinated «rabbi-yehudah-b-ilai» patient community ∧ ¬withinGroup «rabbi-yose-b-chalafta» patient community False := by
  unfold coordinated withinGroup at *
  grind

end Talmud.PatientAmongTheSick
