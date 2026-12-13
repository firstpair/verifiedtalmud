import VerifiedTalmud.Catalog

namespace Talmud.WholeAndBrokenVessels
open Catalog

/- SOURCE: Shabbat 124b:17–18.
MODELING: Use the three Festival readings assigned in order. Variables mark permission for the use discussed in the baraitot. Preserve the three distinct assignments. -/

def yehuda (p : Person) (whole : Prop) (broken : Prop) := p=«rabbi-yehudah-b-ilai» ∧ whole ∧ ¬broken

def shimon (p : Person) (whole : Prop) (broken : Prop) := p=«shimon-bar-yochai» ∧ whole ∧ broken

def nehemiah (p : Person) (whole : Prop) (broken : Prop) := p=«rabbi-nehemiyah» ∧ ¬whole ∧ ¬broken

theorem exhaustiveConstraint (whole : Prop) (broken : Prop) : yehuda «rabbi-yehudah-b-ilai» whole broken ∨ shimon «shimon-bar-yochai» whole broken ∨ nehemiah «rabbi-nehemiyah» whole broken ↔ (broken → whole) := by
  unfold yehuda shimon nehemiah at *
  grind

theorem identifyingTheMiddlePosition (whole : Prop) (broken : Prop) : (yehuda «rabbi-yehudah-b-ilai» whole broken ∨ shimon «shimon-bar-yochai» whole broken ∨ nehemiah «rabbi-nehemiyah» whole broken) → (¬(whole ↔ broken) ↔ yehuda «rabbi-yehudah-b-ilai» whole broken) := by
  unfold yehuda shimon nehemiah at *
  grind

end Talmud.WholeAndBrokenVessels
