import VerifiedTalmud.Catalog

namespace Talmud.LinkedConcerns
open Catalog

/- SOURCE: Shabbat 129a:22.
MODELING: Abstract the conditional rationale jointly given by Rav and Shmuel. The narrative presents a possible two-stage hazard, not a diagnosis or a claim that either factor alone entails the consequence. Evaluate the stated conditional in one hypothetical realization. -/

def rationale (a b : Person) (f s c : Prop) := a=rav ∧ b=«shmuel-(amora)» ∧ (f ∧ s → c)

theorem necessaryDistinction (firstRisk : Prop) (secondRisk : Prop) (consequence : Prop) : rationale rav «shmuel-(amora)» firstRisk secondRisk consequence → ¬consequence → ¬firstRisk ∨ ¬secondRisk := by
  unfold rationale at *
  grind

theorem failureOfIsolatedInference  : rationale rav «shmuel-(amora)» True False True ∧ rationale rav «shmuel-(amora)» True False False ∧ rationale rav «shmuel-(amora)» False True True ∧ rationale rav «shmuel-(amora)» False True False := by
  unfold rationale at *
  grind

end Talmud.LinkedConcerns
