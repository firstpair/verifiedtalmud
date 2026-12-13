import VerifiedTalmud.Catalog

namespace Talmud.BalanceAlternatives
open Catalog

/- SOURCE: Beitzah 28a:1.
MODELING: Compare Judah’s two alternatives with the sages’ complete restriction on use of the scale. Assume each weighing alternative uses it. -/

def exceptional (p : Person) (againstVessel : Prop) (againstOther : Prop) := p=«rabbi-yehudah-b-ilai» ∧ (againstVessel ∨ againstOther)

def rejected (used : Prop) := used

def link (againstVessel : Prop) (againstOther : Prop) (used : Prop) := againstVessel ∨ againstOther → used

theorem direction (againstVessel : Prop) (againstOther : Prop) (used : Prop) : link againstVessel againstOther used → exceptional «rabbi-yehudah-b-ilai» againstVessel againstOther → rejected used := by
  unfold exceptional rejected link at *
  grind

theorem otherUses (againstVessel : Prop) (againstOther : Prop) (used : Prop) : rejected used ∧ ¬exceptional «rabbi-yehudah-b-ilai» againstVessel againstOther ↔ used ∧ ¬againstVessel ∧ ¬againstOther := by
  unfold exceptional rejected at *
  grind

end Talmud.BalanceAlternatives
