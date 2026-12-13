import VerifiedTalmud.Catalog

namespace Talmud.MallukhCorrection
open Catalog

/- SOURCE: Chullin 49a:12–14.
MODELING: Zeira corrects the affirmative attribution to Mallukh yet reports a separate affirmative line via Isaac bar Ami. The closing decision is negative. -/

def recorded (p : Person) (attributed : Prop) (otherLine : Prop) (ruling : Prop) := p=«rebbi-mallukh» ∧ ¬attributed ∧ otherLine ∧ ¬ruling

theorem transmissionGap (attributed : Prop) (otherLine : Prop) (ruling : Prop) : recorded «rebbi-mallukh» attributed otherLine ruling → (attributed ∨ otherLine) ∧ ¬ruling := by
  unfold recorded at *
  grind

theorem conflationImpossible (attributed : Prop) (otherLine : Prop) (ruling : Prop) : recorded «rebbi-mallukh» attributed otherLine ruling → ¬(attributed ↔ otherLine) := by
  unfold recorded at *
  grind

end Talmud.MallukhCorrection
