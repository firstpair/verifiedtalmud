import VerifiedTalmud.Catalog

namespace Talmud.IndistinctExtremes
open Catalog

/- SOURCE: Chullin 45b:19–20.
MODELING: Shmuel gives a boundary by the branches. The two demonstration attempts illustrate two distinct obstacles to recognizing that boundary. Do not infer guaranteed recognition in intermediate cases. -/

def boundary (p : Person) (hidden : Prop) (prominent : Prop) (identified : Prop) := p=«shmuel-(amora)» ∧ ((hidden ∨ prominent) → ¬identified)

theorem necessaryConditions (hidden : Prop) (prominent : Prop) (identified : Prop) : boundary «shmuel-(amora)» hidden prominent identified → identified → ¬hidden ∧ ¬prominent := by
  unfold boundary at *
  grind

theorem intermediateUncertainty (hidden : Prop) (prominent : Prop) : ¬hidden → ¬prominent → boundary «shmuel-(amora)» hidden prominent True ∧ boundary «shmuel-(amora)» hidden prominent False := by
  unfold boundary at *
  grind

end Talmud.IndistinctExtremes
