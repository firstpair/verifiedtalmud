import VerifiedTalmud.Catalog

namespace Talmud.AlignedTrunks
open Catalog

/- SOURCE: Jerusalem Talmud Kilayim 4:1:6.
MODELING: Test the proposed inference from Judah’s interior analogy against Jonah’s alignment distinction. Restrict the latter to the interior example. -/

def broad (p : Person) (interior : Prop) (barSixteen : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (interior → barSixteen)

def qualified (p : Person) (interior : Prop) (aligned : Prop) (barSixteen : Prop) := p=«rabbi-yonah» ∧ (interior ∧ aligned → barSixteen)

theorem exception (interior : Prop) (aligned : Prop) (barSixteen : Prop) : qualified «rabbi-yonah» interior aligned barSixteen ∧ ¬broad «rabbi-yehudah-b-ilai» interior barSixteen ↔ interior ∧ ¬aligned ∧ ¬barSixteen := by
  unfold broad qualified at *
  grind

theorem alignment (interior : Prop) (aligned : Prop) (barSixteen : Prop) : aligned → (broad «rabbi-yehudah-b-ilai» interior barSixteen ↔ qualified «rabbi-yonah» interior aligned barSixteen) := by
  unfold broad qualified at *
  grind

end Talmud.AlignedTrunks
