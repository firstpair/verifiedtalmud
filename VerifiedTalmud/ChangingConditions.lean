import VerifiedTalmud.Catalog

namespace Talmud.ChangingConditions
open Catalog

/- SOURCE: Eruvin 17a:10–12.
MODELING: Compare Huna’s suggested emphasis on surviving walls with the competing distinction based on remaining residents. Treat them as independent binary tests in the proposed comparison. -/

def structureTest (p : Person) (walls : Prop) := p=«rav-huna» ∧ walls

def occupancy (residents : Prop) := residents

theorem separatingChanges (walls : Prop) (residents : Prop) : ¬(structureTest «rav-huna» walls ↔ occupancy residents) ↔ (walls ∧ ¬residents) ∨ (residents ∧ ¬walls) := by
  unfold structureTest occupancy at *
  grind

theorem noDiagnosisUnderJointLoss (walls : Prop) (residents : Prop) : (structureTest «rav-huna» walls ↔ occupancy residents) → ¬(walls ∧ residents) → ¬walls ∧ ¬residents := by
  unfold structureTest occupancy at *
  grind

end Talmud.ChangingConditions
