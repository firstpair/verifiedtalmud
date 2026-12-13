import VerifiedTalmud.Catalog

namespace Talmud.DirectionOfImplication
open Catalog

/- SOURCE: Zevachim 111b:14.
MODELING: Consider only the two liability propositions in the contrast and Simeon's revised implication, holding the final location fixed. No procedure is modeled. -/

def transfer (p : Person) (inside : Prop) (outside : Prop) := p=«shimon-bar-yochai» ∧ (inside → outside)

def reversed (inside : Prop) (outside : Prop) := outside → inside

theorem whichDirectionMatters (inside : Prop) (outside : Prop) : ¬transfer «shimon-bar-yochai» inside outside ∧ reversed inside outside ↔ inside ∧ ¬outside := by
  unfold transfer reversed at *
  grind

theorem coincidingVerdicts (inside : Prop) (outside : Prop) : transfer «shimon-bar-yochai» inside outside ∧ reversed inside outside ↔ (inside ↔ outside) := by
  unfold transfer reversed at *
  grind

end Talmud.DirectionOfImplication
