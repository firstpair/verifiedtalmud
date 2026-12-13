import VerifiedTalmud.Catalog

namespace Talmud.MistakeAlternativesReading
open Catalog

/- SOURCE: Pesachim 72b:9–10.
MODELING: Reconstruct Meir’s exemption through the two grounds in the response. Restrict the test to the errors compared. -/

def eitherGround (p : Person) (busy : Prop) (similar : Prop) := p=«rabbi-meir» ∧ (busy ∨ similar)

theorem excludingConjunction (busy : Prop) (similar : Prop) : (eitherGround «rabbi-meir» busy similar ∧ ¬busy ↔ similar ∧ ¬busy) ∧ (eitherGround «rabbi-meir» busy similar ∧ ¬similar ↔ busy ∧ ¬similar) := by
  unfold eitherGround at *
  grind

theorem missingGrounds (busy : Prop) (similar : Prop) : ¬eitherGround «rabbi-meir» busy similar ↔ ¬busy ∧ ¬similar := by
  unfold eitherGround at *
  grind

end Talmud.MistakeAlternativesReading
