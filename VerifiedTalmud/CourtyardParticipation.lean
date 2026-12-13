import VerifiedTalmud.Catalog

namespace Talmud.CourtyardParticipation
open Catalog

/- SOURCE: Jerusalem Talmud Eruvin 6:8:10.
MODELING: Compare the apparent house condition ascribed to Shmuel with Yohanan's placement permission, leaving the contradictory gatehouse evidence open. -/

def strict (p : Person) (house : Prop) (valid : Prop) := p=«shmuel-(amora)» ∧ (valid → house)

def outside (p : Person) (court : Prop) (alley : Prop) (valid : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (court ∨ alley → valid)

theorem forcedClassification (house : Prop) (court : Prop) (alley : Prop) (valid : Prop) : strict «shmuel-(amora)» house valid → outside «rabbi-yochanan-b-napacha» court alley valid → court ∨ alley → house ∧ valid := by
  unfold strict outside at *
  grind

theorem commonVerdictCriterion (house : Prop) (court : Prop) (alley : Prop) : (∃ v : Prop, strict «shmuel-(amora)» house v ∧ outside «rabbi-yochanan-b-napacha» court alley v) ↔ house ∨ (¬court ∧ ¬alley) := by
  unfold strict outside
  constructor
  · grind
  · intro h
    exact ⟨house,by grind⟩

end Talmud.CourtyardParticipation
