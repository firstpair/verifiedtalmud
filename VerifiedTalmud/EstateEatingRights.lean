import VerifiedTalmud.Catalog

namespace Talmud.EstateEatingRights
open Catalog

/- SOURCE: Yevamot 67a:13.
MODELING: Rabbi Yose's three listed estates only. Track eligibility of each class in the reported family setting. -/

def estates (p : Person) (sons : Prop) (pregnant : Prop) (usufruct : Prop) (estate : Prop) := p=«rabbi-yose-b-chalafta» ∧ (sons ∨ pregnant) ∧ (usufruct ↔ sons) ∧ (estate ↔ sons ∧ ¬pregnant)

theorem differentOutcomes (sons : Prop) (pregnant : Prop) (usufruct : Prop) (estate : Prop) : estates «rabbi-yose-b-chalafta» sons pregnant usufruct estate → (¬(usufruct ↔ estate) ↔ sons ∧ pregnant) := by
  unfold estates at *
  grind

theorem neitherEligible (sons : Prop) (pregnant : Prop) (usufruct : Prop) (estate : Prop) : estates «rabbi-yose-b-chalafta» sons pregnant usufruct estate → (¬usufruct ∧ ¬estate ↔ pregnant ∧ ¬sons) := by
  unfold estates at *
  grind

end Talmud.EstateEatingRights
