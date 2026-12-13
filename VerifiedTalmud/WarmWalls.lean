import VerifiedTalmud.Catalog

namespace Talmud.WarmWalls
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 3:3:15.
MODELING: Contrast Yohanan’s retained wall heat explanation with Rav’s cleared and open allowance. Test compatibility if residual heat defeats permission. -/

def objection (p : Person) (cleared : Prop) (wallsHot : Prop) := p=«rabbi-yochanan-b-napacha» ∧ cleared ∧ wallsHot

def permission (p : Person) (cleared : Prop) (openTop : Prop) := p=rav ∧ cleared ∧ openTop

theorem conflictCondition (cleared : Prop) (openTop : Prop) (wallsHot : Prop) : objection «rabbi-yochanan-b-napacha» cleared wallsHot ∧ permission rav cleared openTop ↔ cleared ∧ openTop ∧ wallsHot := by
  unfold objection permission at *
  grind

theorem possibleReconciliation (cleared : Prop) (openTop : Prop) (wallsHot : Prop) : (openTop → ¬wallsHot) → permission rav cleared openTop → ¬objection «rabbi-yochanan-b-napacha» cleared wallsHot := by
  unfold objection permission at *
  grind

end Talmud.WarmWalls
