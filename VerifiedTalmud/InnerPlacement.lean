import VerifiedTalmud.Catalog

namespace Talmud.InnerPlacement
open Catalog

/- SOURCE: Pesachim 74a:1–2.
MODELING: Treat interior and exterior as exclusive and exhaustive. Use direct heat and absence of cooking moisture as independent common filters, and compare Akiva’s placement with the first opinion. -/

def acceptable (p : Person) (outer : Prop) (direct : Prop) (noMoisture : Prop) := p=Person.akiva ∧ outer ∧ direct ∧ noMoisture

def first (inner : Prop) (direct : Prop) (noMoisture : Prop) := inner ∧ direct ∧ noMoisture

theorem placementContrast (inner : Prop) (outer : Prop) (direct : Prop) (noMoisture : Prop) : (inner ↔ ¬outer) → ¬(acceptable Person.akiva outer direct noMoisture ∧ first inner direct noMoisture) := by
  unfold acceptable first at *
  grind

theorem sharedFailures (inner : Prop) (outer : Prop) (direct : Prop) (noMoisture : Prop) : inner ∨ outer → (¬acceptable Person.akiva outer direct noMoisture ∧ ¬first inner direct noMoisture ↔ ¬direct ∨ ¬noMoisture) := by
  unfold acceptable first at *
  grind

end Talmud.InnerPlacement
