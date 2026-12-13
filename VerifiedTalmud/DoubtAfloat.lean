import VerifiedTalmud.Catalog

namespace Talmud.DoubtAfloat
open Catalog

/- SOURCE: Nazir 64a:1–2.
MODELING: Compare the first opinion with Ulla’s explanation of Shimon on floating impurity. Hold the effect of definite contact constant. -/

def doubtAfloat (p : Person) (certain : Prop) (vessel : Prop) := p=«shimon-bar-yochai» ∧ (certain ∨ vessel)

theorem criterion (certain : Prop) : doubtAfloat «shimon-bar-yochai» certain True ∧ ¬doubtAfloat «shimon-bar-yochai» certain False ↔ ¬certain := by
  unfold doubtAfloat at *
  grind

theorem consequence (certain : Prop) (vessel : Prop) : doubtAfloat «shimon-bar-yochai» certain vessel ∧ ¬certain ↔ vessel ∧ ¬certain := by
  unfold doubtAfloat at *
  grind

end Talmud.DoubtAfloat
