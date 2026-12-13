import VerifiedTalmud.Catalog

namespace Talmud.DovePrecaution
open Catalog

/- SOURCE: Shabbat 142b:18.
MODELING: Rava’s counterfactual. Edibility as raw meat supplies usability. Compare sufficiency without the added item and the distinguished person’s precaution in that case. -/

def ordinary (usable : Prop) (added : Prop) := usable ∨ added

def care (p : Person) (usable : Prop) (prominent : Prop) (added : Prop) := p=rava ∧ (usable ∨ added) ∧ (prominent → added)

theorem extraConstraint (usable : Prop) (prominent : Prop) (added : Prop) : ordinary usable added ∧ ¬care rava usable prominent added ↔ usable ∧ prominent ∧ ¬added := by
  unfold ordinary care at *
  grind

theorem removalTest (usable : Prop) (prominent : Prop) : usable → (care rava usable prominent False ↔ ¬prominent) := by
  unfold care at *
  grind

end Talmud.DovePrecaution
