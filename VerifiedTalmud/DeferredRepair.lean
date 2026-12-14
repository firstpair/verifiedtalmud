import VerifiedTalmud.Catalog

namespace Talmud.DeferredRepair
open Catalog

/- SOURCE: Jerusalem Talmud Moed Katan 1:10:4.
MODELING: Use the restriction on deliberately reserving work with the ladder case allowed by Jonah. Model only the listed kind of damage. -/

def rule (broken : Prop) (planned : Prop) (permitted : Prop) := broken → (permitted ↔ ¬planned)

def caseRule (p : Person) (broken : Prop) (permitted : Prop) := p=«rabbi-yonah» ∧ broken ∧ permitted

theorem whatPermissionPresumes (broken : Prop) (planned : Prop) (permitted : Prop) : caseRule «rabbi-yonah» broken permitted → (rule broken planned permitted ↔ ¬planned) := by
  unfold rule caseRule at *
  grind

theorem costOfPostponement (broken : Prop) (permitted : Prop) : caseRule «rabbi-yonah» broken permitted → ∀ b : Prop, rule broken True b → ¬b := by
  unfold rule caseRule at *
  grind

end Talmud.DeferredRepair
