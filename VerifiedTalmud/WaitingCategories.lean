import VerifiedTalmud.Catalog

namespace Talmud.WaitingCategories
open Catalog

/- SOURCE: Yevamot 42b:2–3.
MODELING: Take the proposed reconstruction as cutting across status at dissolution and prior experience. Limit the test to these dissolutions and leave the abbreviated speaker unresolved. -/

def scope (widowed : Prop) (divorced : Prop) (waiting : Prop) := waiting ↔ widowed ∨ divorced

def collapse (virgin : Prop) (betrothed : Prop) := virgin ↔ betrothed

theorem missingCases (virgin : Prop) (betrothed : Prop) (widowed : Prop) (divorced : Prop) (waiting : Prop) : scope widowed divorced waiting → widowed ∨ divorced → (¬(waiting ∧ collapse virgin betrothed) ↔ (virgin ∧ ¬betrothed) ∨ (¬virgin ∧ betrothed)) := by
  unfold scope collapse at *
  grind

theorem sameResultAcrossCauses (waiting : Prop) : scope True False waiting → ∀ w : Prop, scope False True w → (waiting ↔ w) := by
  unfold scope at *
  grind

end Talmud.WaitingCategories
