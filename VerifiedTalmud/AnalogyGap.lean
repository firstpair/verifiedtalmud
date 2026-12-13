import VerifiedTalmud.Catalog

namespace Talmud.AnalogyGap
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 9:1:10.
MODELING: Model the common question about the downward third generation under both analogy routes. Assume a remaining evidentiary gap needs a further textual ground, as in Yose’s response. -/

def gap (p : Person) (meirRoute : Prop) (downward : Prop) (extra : Prop) := p=«rabbi-meir» ∧ (meirRoute ∧ downward → extra)

def parallel (otherRoute : Prop) (downward : Prop) (extra : Prop) := otherRoute ∧ downward → extra

theorem commonNeed (meirRoute : Prop) (otherRoute : Prop) (downward : Prop) (extra : Prop) : gap «rabbi-meir» meirRoute downward extra → parallel otherRoute downward extra → meirRoute ∨ otherRoute → downward → extra := by
  unfold gap parallel at *
  grind

theorem combinedRule (meirRoute : Prop) (otherRoute : Prop) (downward : Prop) (extra : Prop) : gap «rabbi-meir» meirRoute downward extra ∧ parallel otherRoute downward extra ↔ ((meirRoute ∨ otherRoute) ∧ downward → extra) := by
  unfold gap parallel at *
  grind

end Talmud.AnalogyGap
