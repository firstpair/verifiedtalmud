import VerifiedTalmud.Catalog

namespace Talmud.UnassignedAdvice
open Catalog

/- SOURCE: Sotah 42b:14.
MODELING: One advises sharing and one removing the care from mind. Preserve anonymity of the allocation in the Ammi and Assi dispute. No therapeutic claim. -/

def report (p : Person) (ammiShare : Prop) (assiShare : Prop) := (p=«rabbi-ammi» ∨ p=«rabbi-assi») ∧ ((ammiShare ∧ ¬assiShare) ∨ (assiShare ∧ ¬ammiShare))

theorem noUniqueAttribution (ammiShare : Prop) (assiShare : Prop) : report «rabbi-ammi» ammiShare assiShare ↔ report «rabbi-assi» assiShare ammiShare := by
  unfold report at *
  grind

theorem conditionalRecovery (ammiShare : Prop) (assiShare : Prop) : report «rabbi-ammi» ammiShare assiShare → (ammiShare ↔ ¬assiShare) := by
  unfold report at *
  grind

end Talmud.UnassignedAdvice
