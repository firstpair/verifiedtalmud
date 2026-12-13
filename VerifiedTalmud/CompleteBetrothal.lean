import VerifiedTalmud.Catalog

namespace Talmud.CompleteBetrothal
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 5:1:3–4.
MODELING: Model Simeon’s alternatives as either full effect or none. Compare Eleazar ben Arakh’s affirmative resolution. -/

def alternatives (p : Person) (anyEffect : Prop) (complete : Prop) := p=«shimon-bar-yochai» ∧ (anyEffect ↔ complete)

def resolved (p : Person) (anyEffect : Prop) (complete : Prop) := p=«rabbi-elazar-b-arakh» ∧ complete ∧ anyEffect

theorem residualPossibility (anyEffect : Prop) (complete : Prop) : alternatives «shimon-bar-yochai» anyEffect complete ∧ ¬resolved «rabbi-elazar-b-arakh» anyEffect complete ↔ ¬anyEffect ∧ ¬complete := by
  unfold alternatives resolved at *
  grind

theorem minimalEvidence (anyEffect : Prop) (complete : Prop) : alternatives «shimon-bar-yochai» anyEffect complete → (resolved «rabbi-elazar-b-arakh» anyEffect complete ↔ anyEffect) := by
  unfold alternatives resolved at *
  grind

end Talmud.CompleteBetrothal
