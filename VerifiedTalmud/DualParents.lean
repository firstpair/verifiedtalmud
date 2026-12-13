import VerifiedTalmud.Catalog

namespace Talmud.DualParents
open Catalog

/- SOURCE: Nazir 49a:1–3.
MODELING: The answer to Akiva's two-parent question uses certainty of birth in one direction and family line in the other. Treat each as independently blocking one inference. -/

def dualParents (p : Person) (father : Prop) (mother : Prop) (certainty : Prop) (lineage : Prop) := p=Person.akiva ∧ ((father ∨ (mother ∧ ¬lineage)) ∧ (mother ∨ (father ∧ ¬certainty)))

theorem criterion (father : Prop) (mother : Prop) : dualParents Person.akiva father mother True True ↔ father ∧ mother := by
  unfold dualParents at *
  grind

theorem consequence (certainty : Prop) (lineage : Prop) : dualParents Person.akiva True False certainty lineage ↔ ¬certainty := by
  unfold dualParents at *
  grind

end Talmud.DualParents
