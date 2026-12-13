import VerifiedTalmud.Catalog

namespace Talmud.PreservationException
open Catalog

/- SOURCE: Temurah 14b:4–5.
MODELING: Compare the writing restriction and a possible extension from Yohanan and Lakish’s preservation rationale. Keep the proposed novel-material exception conditional. -/

def ordinary (oral : Prop) := ¬oral

def proposed (p : Person) (oral : Prop) (risk : Prop) (newMatter : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (¬oral ∨ (risk ∧ newMatter))

theorem exceptionalCases (oral : Prop) (risk : Prop) (newMatter : Prop) : proposed «rabbi-yochanan-b-napacha» oral risk newMatter ∧ ¬ordinary oral ↔ oral ∧ risk ∧ newMatter := by
  unfold ordinary proposed at *
  grind

theorem noBlanketLicense (oral : Prop) (risk : Prop) (newMatter : Prop) : ¬newMatter ∨ ¬risk → (proposed «rabbi-yochanan-b-napacha» oral risk newMatter ↔ ordinary oral) := by
  unfold ordinary proposed at *
  grind

end Talmud.PreservationException
