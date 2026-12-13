import VerifiedTalmud.Catalog

namespace Talmud.ApproachAnalogy
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 7:7:4.
MODELING: Zeira’s textual distinction tested against the objection. Model Abbahu’s approach linkage as supplying the missing connection, not as literal identical wording. -/

def gap (p : Person) (explicitKin : Prop) := p=«rav-zera» ∧ ¬explicitKin

def unresolved (p : Person) (explicitKin : Prop) (linked : Prop) := p=«rabbi-abahu» ∧ ¬(explicitKin ∨ linked)

theorem reachOfAnswer (explicitKin : Prop) (linked : Prop) : gap «rav-zera» explicitKin ∧ ¬unresolved «rabbi-abahu» explicitKin linked ↔ ¬explicitKin ∧ linked := by
  unfold gap unresolved at *
  grind

theorem residualCases (explicitKin : Prop) (linked : Prop) : unresolved «rabbi-abahu» explicitKin linked → gap «rav-zera» explicitKin ∧ ¬linked := by
  unfold gap unresolved at *
  grind

end Talmud.ApproachAnalogy
