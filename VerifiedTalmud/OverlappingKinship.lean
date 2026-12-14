import VerifiedTalmud.Catalog

namespace Talmud.OverlappingKinship
open Catalog

/- SOURCE: Sanhedrin 53b:15–16.
MODELING: Model Rava’s reading of Yehuda as giving the mother category precedence where both classifications apply. Wife denotes father’s wife. -/

def assignment (a b : Person) (m w x y : Prop) := a=rava ∧ b=«rabbi-yehudah-b-ilai» ∧ (x ↔ m) ∧ (y ↔ w ∧ ¬m)

theorem noDualCount (mother : Prop) (wife : Prop) (first : Prop) (second : Prop) : assignment rava «rabbi-yehudah-b-ilai» mother wife first second → ((first ∨ second) ↔ mother ∨ wife) ∧ ¬(first ∧ second) := by
  unfold assignment at *
  grind

theorem hiddenOverlap  : assignment rava «rabbi-yehudah-b-ilai» True True True False ∧ assignment rava «rabbi-yehudah-b-ilai» True False True False := by
  unfold assignment at *
  grind

end Talmud.OverlappingKinship
