import VerifiedTalmud.Catalog

namespace Talmud.InvestitureGrounds
open Catalog

/- SOURCE: Horayot 12a:19.
MODELING: Meir’s extension of the priestly category. Hold the office fixed and compare investiture routes. -/

def expanded (p : Person) (oil : Prop) (garments : Prop) := p=«rabbi-meir» ∧ (oil ∨ garments)

theorem newCases (oil : Prop) (garments : Prop) : expanded «rabbi-meir» oil garments ∧ ¬oil ↔ garments ∧ ¬oil := by
  unfold expanded at *
  grind

theorem overlapTest (oil : Prop) (garments : Prop) : (expanded «rabbi-meir» oil garments ↔ oil) ↔ (garments → oil) := by
  unfold expanded at *
  grind

end Talmud.InvestitureGrounds
