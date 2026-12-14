import VerifiedTalmud.Catalog

namespace Talmud.ConsultationPriorities
open Catalog

/- SOURCE: Jerusalem Talmud Nazir 7:1:12.
MODELING: Compare the recorded consultations with the priority implicit in Abbahu’s rebuke. This tests whom the priests consulted on each occasion, not an implicit ruling about impurity. -/

def record (p : Person) (blessing : Prop) (meal : Prop) := p=«rabbi-abahu» ∧ ¬blessing ∧ meal

def priority (blessing : Prop) (meal : Prop) := meal → blessing

theorem whyTheQuestionBites (blessing : Prop) (meal : Prop) : record «rabbi-abahu» blessing meal → ¬priority blessing meal ∧ (blessing → meal) := by
  unfold record priority at *
  grind

theorem waysToRepair (blessing : Prop) (meal : Prop) : record «rabbi-abahu» blessing meal → priority (¬blessing) meal ∧ priority blessing (¬meal) := by
  unfold record priority at *
  grind

end Talmud.ConsultationPriorities
