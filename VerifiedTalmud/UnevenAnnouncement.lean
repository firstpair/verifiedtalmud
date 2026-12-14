import VerifiedTalmud.Catalog

namespace Talmud.UnevenAnnouncement
open Catalog

/- SOURCE: Yevamot 36a:11–12.
MODELING: Track the proposed publicity objection for one observer when a viable child would necessitate correction. Risk denotes an opportunity to misunderstand, not an actual judgment. -/

def exposure (attended : Prop) (informed : Prop) (viable : Prop) (risk : Prop) := risk ↔ viable ∧ attended ∧ ¬informed

def coverage (attended : Prop) (informed : Prop) := attended → informed

theorem reachCondition (attended : Prop) (informed : Prop) (viable : Prop) (risk : Prop) : exposure attended informed viable risk → viable → (¬risk ↔ coverage attended informed) := by
  unfold exposure coverage at *
  grind

theorem residualIssue (attended : Prop) (informed : Prop) (viable : Prop) (risk : Prop) : exposure attended informed viable risk → ¬coverage attended informed → (¬risk ↔ ¬viable) := by
  unfold exposure coverage at *
  grind

end Talmud.UnevenAnnouncement
