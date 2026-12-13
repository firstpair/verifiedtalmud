import VerifiedTalmud.Catalog

namespace Talmud.StickyFig
open Catalog

/- SOURCE: Shabbat 7b:7.
MODELING: Compare Yohanan’s sticking case with the hypothetical resting place in a public-domain cavity. Treat them as two candidate ways of establishing rest. -/

def fig (p : Person) (sticks : Prop) := p=«rabbi-yochanan-b-napacha» ∧ sticks

def additional (hole : Prop) (publicStatus : Prop) := hole ∧ publicStatus

theorem alternativeRoute (sticks : Prop) (hole : Prop) (publicStatus : Prop) : ¬fig «rabbi-yochanan-b-napacha» sticks → (additional hole publicStatus ↔ ¬sticks ∧ hole ∧ publicStatus) := by
  unfold fig additional at *
  grind

theorem redundancyCondition (sticks : Prop) (hole : Prop) (publicStatus : Prop) : (fig «rabbi-yochanan-b-napacha» sticks ∨ additional hole publicStatus ↔ fig «rabbi-yochanan-b-napacha» sticks) ↔ (additional hole publicStatus → sticks) := by
  unfold fig additional at *
  grind

end Talmud.StickyFig
