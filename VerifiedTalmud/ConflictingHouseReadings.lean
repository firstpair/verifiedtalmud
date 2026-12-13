import VerifiedTalmud.Catalog

namespace Talmud.ConflictingHouseReadings
open Catalog

/- SOURCE: Chullin 12a:15.
MODELING: Reconstruct the challenge to Rabbi's latter statement. Assume the two possible locations and that a point of dispute is needed. The contrary heap judgment is the premise of the closing challenge only. -/

def candidate (p : Person) (house : Prop) (heap : Prop) (dispute : Prop) (allowed : Prop) := p=rabi ∧ (house ∨ heap) ∧ dispute ∧ (house → ¬dispute) ∧ allowed

def contrary (heap : Prop) (allowed : Prop) := heap → ¬allowed

theorem forcedLocation (house : Prop) (heap : Prop) (dispute : Prop) (allowed : Prop) : candidate rabi house heap dispute allowed → ¬house ∧ heap ∧ allowed := by
  unfold candidate at *
  grind

theorem sourceOfInconsistency (house : Prop) (heap : Prop) (dispute : Prop) (allowed : Prop) : (candidate rabi house heap dispute allowed → ¬contrary heap allowed) ∧ contrary False True := by
  unfold candidate contrary at *
  grind

end Talmud.ConflictingHouseReadings
