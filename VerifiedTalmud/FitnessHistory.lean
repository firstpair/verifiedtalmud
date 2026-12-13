import VerifiedTalmud.Catalog

namespace Talmud.FitnessHistory
open Catalog

/- SOURCE: Bekhorot 9b:21–22.
MODELING: Restrict to the list Rava cites. Test Shimon’s prior-fitness exception for meat and milk against the earlier blanket inclusion. -/

def included (p : Person) (meatMilk prior : Prop) := p=«shimon-bar-yochai» ∧ meatMilk ∧ prior

theorem gap (m p : Prop) : ¬included «shimon-bar-yochai» m p ↔ ¬m ∨ ¬p := by
  unfold included at *
  grind

theorem change (m : Prop) : included «shimon-bar-yochai» m True ∧ ¬included «shimon-bar-yochai» m False ↔ m := by
  unfold included at *
  grind

end Talmud.FitnessHistory
