import VerifiedTalmud.Catalog

namespace Talmud.NorthernRoute
open Catalog

/- SOURCE: Yoma 51b:7–10.
MODELING: Hold Yose's northern entrance fixed. Treat the table alignment and decorum suggestions for Meir as alternate sufficient accounts, not biographical commitments. -/

def explain (p : Person) (northSouth : Prop) (blocked : Prop) (respect : Prop) := p=«rabbi-meir» ∧ (northSouth ∧ blocked ∨ ¬northSouth ∧ respect)

theorem forcingOrientation (northSouth : Prop) (blocked : Prop) (respect : Prop) : explain «rabbi-meir» northSouth blocked respect → ¬blocked → ¬northSouth ∧ respect := by
  unfold explain at *
  grind

theorem indeterminateOrientation (blocked : Prop) (respect : Prop) : explain «rabbi-meir» True blocked respect ∧ explain «rabbi-meir» False blocked respect ↔ blocked ∧ respect := by
  unfold explain at *
  grind

end Talmud.NorthernRoute
