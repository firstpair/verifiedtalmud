import VerifiedTalmud.Catalog

namespace Talmud.PriorDissolution
open Catalog

/- SOURCE: Bekhorot 22a:3–4.
MODELING: Shimon accepts an earlier presence but invokes dissolution before emergence. Contrast the unqualified inference and its restriction to surviving presence. -/

def ordinary (placenta : Prop) (impure : Prop) := placenta → impure

def qualified (p : Person) (placenta : Prop) (prior : Prop) (impure : Prop) := p=«shimon-bar-yochai» ∧ (placenta → ¬prior → impure)

theorem crucialDifference (placenta : Prop) (prior : Prop) (impure : Prop) : qualified «shimon-bar-yochai» placenta prior impure ∧ ¬ordinary placenta impure ↔ placenta ∧ prior ∧ ¬impure := by
  unfold ordinary qualified at *
  grind

theorem noDistinctionOtherwise (placenta : Prop) (prior : Prop) (impure : Prop) : ¬prior → (qualified «shimon-bar-yochai» placenta prior impure ↔ ordinary placenta impure) := by
  unfold ordinary qualified at *
  grind

end Talmud.PriorDissolution
