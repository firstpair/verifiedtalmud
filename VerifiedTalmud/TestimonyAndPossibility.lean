import VerifiedTalmud.Catalog

namespace Talmud.TestimonyAndPossibility
open Catalog

/- SOURCE: Yevamot 120b:6–7.
MODELING: Separate a presumption about the outcome from Rabbi Shimon ben Elazar's refusal of conclusive testimony in the face of a surviving alternative. This is an evidentiary model only. -/

def first (reported : Prop) (assumedFinal : Prop) := assumedFinal → reported

def second (p : Person) (outcomePossible : Prop) (reported : Prop) := p=«rabbi-shimon-b-elazar» ∧ (outcomePossible → ¬reported)

theorem differentEvidentiaryStandards (outcomePossible : Prop) (reported : Prop) (assumedFinal : Prop) : assumedFinal → outcomePossible → (first reported assumedFinal ↔ ¬second «rabbi-shimon-b-elazar» outcomePossible reported) := by
  unfold first second at *
  grind

theorem compatibilityConstraint (outcomePossible : Prop) (reported : Prop) (assumedFinal : Prop) : first reported assumedFinal → second «rabbi-shimon-b-elazar» outcomePossible reported → outcomePossible → ¬assumedFinal ∧ ¬reported := by
  unfold first second at *
  grind

end Talmud.TestimonyAndPossibility
