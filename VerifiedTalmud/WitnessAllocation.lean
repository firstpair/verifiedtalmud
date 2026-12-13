import VerifiedTalmud.Catalog

namespace Talmud.WitnessAllocation
open Catalog

/- SOURCE: Jerusalem Talmud Kiddushin 1:3:3.
MODELING: Interpret the two textual witness expressions with separate functions. The sealing clause already supplies document witnesses. Restrict the remaining options to the two proposed. -/

def allocation (sealClause : Prop) (additional : Prop) (distinct : Prop) (document : Prop) (possession : Prop) := (sealClause → document) ∧ (additional → possession ∨ document) ∧ (distinct ∧ sealClause ∧ additional → possession)

theorem redundancyArgument (sealClause : Prop) (additional : Prop) (distinct : Prop) (document : Prop) (possession : Prop) : allocation sealClause additional distinct document possession → sealClause → additional → distinct → document ∧ possession := by
  unfold allocation at *
  grind

theorem costOfDocumentAlone (sealClause : Prop) (additional : Prop) (distinct : Prop) (document : Prop) (possession : Prop) : allocation sealClause additional distinct document possession → sealClause → additional → ¬possession → ¬distinct ∧ document := by
  unfold allocation at *
  grind

end Talmud.WitnessAllocation
