import VerifiedTalmud.Catalog

namespace Talmud.CorrespondingCounsel
open Catalog

/- SOURCE: Chagigah 5b:5–6.
MODELING: Read Yehoshua’s homiletic assurance in one direction only. Model the feared asymmetry as opposing wisdom with counsel absent. -/

def reply (p : Person) (counsel : Prop) (wisdom : Prop) := p=«rabbi-yehoshua-b-hananyah» ∧ (¬counsel → ¬wisdom)

def fear (counsel : Prop) (wisdom : Prop) (unanswered : Prop) := unanswered ↔ wisdom ∧ ¬counsel

theorem asymmetryExcluded (counsel : Prop) (wisdom : Prop) (unanswered : Prop) : reply «rabbi-yehoshua-b-hananyah» counsel wisdom → fear counsel wisdom unanswered → ¬unanswered := by
  unfold reply fear at *
  grind

theorem converseUnsupported (counsel : Prop) (wisdom : Prop) : (reply «rabbi-yehoshua-b-hananyah» counsel wisdom → wisdom → counsel) ∧ reply «rabbi-yehoshua-b-hananyah» True False := by
  unfold reply at *
  grind

end Talmud.CorrespondingCounsel
