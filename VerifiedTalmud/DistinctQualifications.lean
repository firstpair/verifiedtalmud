import VerifiedTalmud.Catalog

namespace Talmud.DistinctQualifications
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 4:15:3.
MODELING: Use Rav’s reported lineage case. Ordinary acceptance and eligibility in the priestly context are different questions. -/

def account (p : Person) (daughter : Prop) (ordinary : Prop) (priestly : Prop) := p=rav ∧ ordinary ∧ (daughter → ¬priestly)

def blanket (ordinary : Prop) (priestly : Prop) := ordinary → priestly

theorem failedTransfer (daughter : Prop) (ordinary : Prop) (priestly : Prop) : account rav daughter ordinary priestly → daughter → ¬blanket ordinary priestly := by
  unfold account blanket at *
  grind

theorem logicalResidue (daughter : Prop) (ordinary : Prop) (priestly : Prop) : account rav daughter ordinary priestly ∧ blanket ordinary priestly ↔ ordinary ∧ priestly ∧ ¬daughter := by
  unfold account blanket at *
  grind

end Talmud.DistinctQualifications
