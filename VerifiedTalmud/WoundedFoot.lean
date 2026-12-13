import VerifiedTalmud.SingleSandal

namespace Talmud.WoundedFoot
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 6:2:10.
MODELING: Exactly one foot is wounded and one sandal worn. Use the placement predicates of Shabbat 61a:1-2 without transferring its attributions to the Jerusalem report. -/

def samuel (p : Person) (leftWound : Prop) (leftWorn : Prop) := p=«shmuel-(amora)» ∧ (leftWound ↔ ¬leftWorn)

def yohanan (p : Person) (leftWound : Prop) (leftWorn : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (leftWound ↔ leftWorn)

theorem woundedAlignment (leftWound : Prop) (leftWorn : Prop) : yohanan «rabbi-yochanan-b-napacha» leftWound leftWorn ↔ SingleSandal.test «rav-huna» leftWound leftWorn := by
  simp [yohanan, SingleSandal.test]

theorem unwoundedAlignment (leftWound : Prop) (leftWorn : Prop) : samuel «shmuel-(amora)» leftWound leftWorn ↔ SingleSandal.test «rav-hiyya-b-rav» leftWound leftWorn := by
  simp [samuel, SingleSandal.test, «rav-huna», «rav-hiyya-b-rav»] <;> grind

end Talmud.WoundedFoot
