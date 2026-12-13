import VerifiedTalmud.Catalog

namespace Talmud.AgentInclusion
open Catalog

/- SOURCE: Kiddushin 41b:12–14.
MODELING: The discussion under Shimon tests a reading that excludes agents with other nonowners. Distinguish actual authority to act from owning the produce. Hold all other qualifications fixed. -/

def included (p : Person) (owner : Prop) (authorized : Prop) := p=«shimon-bar-yochai» ∧ (owner ∨ authorized)

theorem criterion (owner : Prop) (authorized : Prop) : included «shimon-bar-yochai» owner authorized ∧ ¬owner ↔ authorized ∧ ¬owner := by
  unfold included at *
  grind

theorem consequence (owner : Prop) (authorized : Prop) : ¬included «shimon-bar-yochai» owner authorized ↔ ¬owner ∧ ¬authorized := by
  unfold included at *
  grind

end Talmud.AgentInclusion
