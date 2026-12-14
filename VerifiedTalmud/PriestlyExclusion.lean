import VerifiedTalmud.Catalog

namespace Talmud.PriestlyExclusion
open Catalog

/- SOURCE: Pesachim 81a:9–11.
MODELING: In the discussion under Yosei’s prospective rule, represent the proposed priestly reading and the competing owner reading as alternative explanations for the exclusion. Barred denotes the added restriction assumed by the answer. -/

def fits (p : Person) (priest : Prop) (owner : Prop) (barred : Prop) := p=«rabbi-yose-b-chalafta» ∧ (priest ∨ (owner ∧ barred))

theorem argumentByElimination (priest : Prop) (owner : Prop) (barred : Prop) : fits «rabbi-yose-b-chalafta» priest owner barred → (¬owner ∨ ¬barred) → priest := by
  unfold fits at *
  grind

theorem counterreading  : fits «rabbi-yose-b-chalafta» False True True ∧ ¬fits «rabbi-yose-b-chalafta» False True False := by
  unfold fits at *
  grind

end Talmud.PriestlyExclusion
