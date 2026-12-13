import VerifiedTalmud.Catalog

namespace Talmud.MortarCounterargument
open Catalog

/- SOURCE: Niddah 36b:24.
MODELING: Sheila bar Avina supplies a second failure mode in the metaphor. Do not identify the speaker with the tanna whose names he invokes. -/

def vulnerable (p : Person) (rot : Prop) (fracture : Prop) := p=«sheila-b-avina» ∧ (rot ∨ fracture)

theorem residualRisk (rot : Prop) (fracture : Prop) : ¬rot → (vulnerable «sheila-b-avina» rot fracture ↔ fracture) := by
  unfold vulnerable at *
  grind

theorem counterexampleCondition (rot : Prop) (fracture : Prop) : vulnerable «sheila-b-avina» rot fracture ∧ ¬rot ↔ fracture ∧ ¬rot := by
  unfold vulnerable at *
  grind

end Talmud.MortarCounterargument
