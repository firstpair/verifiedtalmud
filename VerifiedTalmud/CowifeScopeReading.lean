import VerifiedTalmud.Catalog

namespace Talmud.CowifeScopeReading
open Catalog

/- SOURCE: Jerusalem Talmud Kiddushin 1:1:31.
MODELING: Isaac asks whether the undifferentiated wording covers release through another widow. Contrast two possible scopes and keep the two-widow question open. -/

def single (own : Prop) := own

def extended (second : Prop) (own : Prop) (other : Prop) := own ∨ (second ∧ other)

theorem limitOfTheSingleCase (second : Prop) (own : Prop) (other : Prop) : ¬(single own ↔ extended second own other) ↔ second ∧ other ∧ ¬own := by
  unfold single extended at *
  grind

theorem necessityOfTheOtherAct (second : Prop) (own : Prop) (other : Prop) : second → (¬extended second own other ↔ ¬own ∧ ¬other) := by
  unfold extended at *
  grind

end Talmud.CowifeScopeReading
