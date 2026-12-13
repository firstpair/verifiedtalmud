import VerifiedTalmud.Catalog

namespace Talmud.WaterBirdDistinction
open Catalog

/- SOURCE: Chullin 56a:11–12.
MODELING: Test the unqualified additional classification against the reply restricting it to water birds. Hold other grounds absent. Condition is the disputed case with the separate disqualifier absent. -/

def universal (condition : Prop) (barred : Prop) := condition → barred

def limited (waterBird : Prop) (condition : Prop) (barred : Prop) := condition ∧ waterBird → barred

theorem scopeOfCounterexample (waterBird : Prop) (condition : Prop) (barred : Prop) : ¬universal condition barred → (limited waterBird condition barred ↔ ¬waterBird) := by
  unfold universal limited at *
  grind

theorem waterCase (waterBird : Prop) (condition : Prop) (barred : Prop) : waterBird → (universal condition barred ↔ limited waterBird condition barred) := by
  unfold universal limited at *
  grind

end Talmud.WaterBirdDistinction
