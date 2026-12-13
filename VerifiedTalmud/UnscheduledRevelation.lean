import VerifiedTalmud.Catalog

namespace Talmud.UnscheduledRevelation
open Catalog

/- SOURCE: Yevamot 62a:2.
MODELING: Model Moses' a fortiori move as an explicit bridge from preparation for fixed revelation to continuing readiness when revelation is always possible. Do not assert the bridge independently. -/

def bridge (p : Person) (fixedRequirement : Prop) (continuousRequirement : Prop) (unscheduled : Prop) := p=«moses» ∧ (fixedRequirement ∧ unscheduled → continuousRequirement)

theorem countermodelTest (fixedRequirement : Prop) (continuousRequirement : Prop) (unscheduled : Prop) : bridge «moses» fixedRequirement continuousRequirement unscheduled → fixedRequirement → ¬continuousRequirement → ¬unscheduled := by
  unfold bridge at *
  grind

theorem directionMatters (unscheduled : Prop) : unscheduled → bridge «moses» True True unscheduled ∧ bridge «moses» False True unscheduled := by
  unfold bridge at *
  grind

end Talmud.UnscheduledRevelation
