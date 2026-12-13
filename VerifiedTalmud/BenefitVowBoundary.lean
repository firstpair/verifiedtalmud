import VerifiedTalmud.Catalog

namespace Talmud.BenefitVowBoundary
open Catalog

/- SOURCE: Megillah 8a:1–2.
MODELING: Restrict to passage and the two utensil classes, with passage disjoint from utensils. Difference records disagreement of restrictions. -/

def scope (crossing : Prop) (tool : Prop) (food : Prop) := (crossing ↔ ¬tool) ∧ (food → tool)

def listRule (crossing : Prop) (tool : Prop) (food : Prop) (diff : Prop) := diff ↔ crossing ∨ (tool ∧ ¬food)

theorem inferringAgreement (crossing : Prop) (tool : Prop) (food : Prop) (diff : Prop) : scope crossing tool food → listRule crossing tool food diff → (¬diff ↔ tool ∧ food) := by
  unfold scope listRule at *
  grind

theorem classificationByUse (crossing : Prop) (tool : Prop) (food : Prop) (diff : Prop) : scope crossing tool food → listRule crossing tool food diff → tool → diff → ¬food ∧ ¬crossing := by
  unfold scope listRule at *
  grind

end Talmud.BenefitVowBoundary
