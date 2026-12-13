import VerifiedTalmud.Catalog

namespace Talmud.PurposeMismatch
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 6:5:1.
MODELING: In other offerings designated for Passover, test suitability. Contrast this with the reversed direction of misdesignation. The separate public-offering analogy is outside this table. -/

def liable (p : Person) towardPassover (suitable : Prop) :=
 (p=Person.eliezer ∧ (True)) ∨ (p=«rabbi-yehoshua-b-hananyah» ∧ (¬towardPassover ∨ ¬suitable))

theorem contrast towardPassover (suitable : Prop) : liable Person.eliezer towardPassover suitable ∧ ¬liable «rabbi-yehoshua-b-hananyah» towardPassover suitable ↔ towardPassover ∧ suitable := by
  have ne : Person.eliezer ≠ «rabbi-yehoshua-b-hananyah» := by decide
  unfold liable; grind

theorem intersection towardPassover (suitable : Prop) : suitable → (¬liable «rabbi-yehoshua-b-hananyah» towardPassover suitable ↔ towardPassover) := by
  have ne : Person.eliezer ≠ «rabbi-yehoshua-b-hananyah» := by decide
  unfold liable; grind

end Talmud.PurposeMismatch
