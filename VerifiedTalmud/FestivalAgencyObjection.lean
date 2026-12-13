import VerifiedTalmud.Catalog

namespace Talmud.FestivalAgencyObjection
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 3:3:5.
MODELING: Separate Eliezer's reply based on automatic occurrence from Joshua's comparison to a direct festival action. Consider only the proposed ground of prohibition. -/

def reply (p : Person) (automatic : Prop) (direct : Prop) := p=Person.eliezer ∧ automatic ∧ (automatic → ¬direct)

def challenge (p : Person) (direct : Prop) (barred : Prop) := p=«rabbi-yehoshua-b-hananyah» ∧ (direct → barred)

theorem insufficientPremise (automatic : Prop) (direct : Prop) : reply Person.eliezer automatic direct → challenge «rabbi-yehoshua-b-hananyah» direct False ∧ challenge «rabbi-yehoshua-b-hananyah» direct True := by
  unfold reply challenge at *
  grind

theorem aBroaderRuleWouldDiffer (automatic : Prop) (direct : Prop) (barred : Prop) : reply Person.eliezer automatic direct → ¬barred → challenge «rabbi-yehoshua-b-hananyah» direct barred ∧ ¬(direct ∨ automatic → barred) := by
  unfold reply challenge at *
  grind

end Talmud.FestivalAgencyObjection
