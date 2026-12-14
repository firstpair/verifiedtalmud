import VerifiedTalmud.Catalog

namespace Talmud.AbsentEvidence
open Catalog

/- SOURCE: Nazir 59a:4.
MODELING: Test the inference from observed absence to deliberate action against Shimon bar Abba's alternative about Yohanan. Use a two-cause hypothesis for this argument only. -/

def possible (p : Person) (absent : Prop) (age : Prop) (deliberate : Prop) := p=«rabbi-shimon-b-abba» ∧ (absent → age ∨ deliberate)

def inference (absent : Prop) (deliberate : Prop) := absent → deliberate

theorem countercase (absent : Prop) (age : Prop) (deliberate : Prop) : possible «rabbi-shimon-b-abba» absent age deliberate → ¬inference absent deliberate → age := by
  unfold possible inference at *
  grind

theorem eliminatingTheAlternative (absent : Prop) (age : Prop) (deliberate : Prop) : ¬age → (possible «rabbi-shimon-b-abba» absent age deliberate ↔ inference absent deliberate) := by
  unfold possible inference at *
  grind

end Talmud.AbsentEvidence
