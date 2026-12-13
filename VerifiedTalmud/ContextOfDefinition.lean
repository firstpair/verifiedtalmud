import VerifiedTalmud.Catalog

namespace Talmud.ContextOfDefinition
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 6:1:4.
MODELING: Yohanan's reported category boundary is tested by eliminating two contexts where the distinction would have no effect. The residual context is the widow and high priest case. -/

def options (p : Person) (ordinary : Prop) (designated : Prop) (special : Prop) (distinction : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (ordinary ∨ designated ∨ special) ∧ (ordinary → ¬distinction) ∧ (designated → ¬distinction)

theorem residualCase (ordinary : Prop) (designated : Prop) (special : Prop) (distinction : Prop) : options «rabbi-yochanan-b-napacha» ordinary designated special distinction → distinction → special ∧ ¬ordinary ∧ ¬designated := by
  unfold options at *
  grind

theorem missingPremise (ordinary : Prop) (designated : Prop) (special : Prop) (distinction : Prop) : distinction → ((ordinary ∨ designated ∨ special) ∧ (ordinary → ¬distinction) ∧ ¬special ↔ designated ∧ ¬ordinary ∧ ¬special) := by
  grind

end Talmud.ContextOfDefinition
