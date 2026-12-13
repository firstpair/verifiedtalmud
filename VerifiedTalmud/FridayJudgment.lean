import VerifiedTalmud.Catalog

namespace Talmud.FridayJudgment
open Catalog

/- SOURCE: Jerusalem Talmud Beitzah 5:2:11.
MODELING: The closing distinction permits monetary adjudication under Torah law while Abbahu’s Friday restriction governs practice. Test identifying those levels. -/

def reading (p : Person) (torah : Prop) (practice : Prop) := p=«rabbi-abahu» ∧ torah ∧ ¬practice

def collapsed (torah : Prop) (practice : Prop) (sameLevel : Prop) := sameLevel → (torah ↔ practice)

theorem necessaryDistinction (torah : Prop) (practice : Prop) (sameLevel : Prop) : reading «rabbi-abahu» torah practice → collapsed torah practice sameLevel → ¬sameLevel := by
  unfold reading collapsed at *
  grind

theorem directionOfImplication (torah : Prop) (practice : Prop) : reading «rabbi-abahu» torah practice → (practice → torah) ∧ ¬(torah → practice) := by
  unfold reading at *
  grind

end Talmud.FridayJudgment
