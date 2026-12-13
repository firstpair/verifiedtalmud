import VerifiedTalmud.Catalog

namespace Talmud.HeirsAndPartnership
open Catalog

/- SOURCE: Zevachim 5b:18–19.
MODELING: Model the tension between Yohanan's two inheritance reports. Test the proposed common acquisition theory through a single partnership flag. No converse from inability to substitute is assumed. -/

def reports (p : Person) (partnership : Prop) (substitution : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ¬partnership ∧ ¬substitution

def bridge (acquired : Prop) (partnership : Prop) (substitution : Prop) := (acquired → partnership) ∧ (partnership → ¬substitution)

theorem mealOfferingObstacle (acquired : Prop) (partnership : Prop) (substitution : Prop) : reports «rabbi-yochanan-b-napacha» partnership substitution → bridge acquired partnership substitution → ¬acquired := by
  unfold reports bridge at *
  grind

theorem whyTheSecondReportIsInconclusive (substitution : Prop) : ¬substitution → bridge True True substitution ∧ bridge False False substitution := by
  unfold bridge at *
  grind

end Talmud.HeirsAndPartnership
