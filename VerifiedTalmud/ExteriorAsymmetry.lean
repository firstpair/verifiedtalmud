import VerifiedTalmud.Catalog

namespace Talmud.ExteriorAsymmetry
open Catalog

/- SOURCE: Niddah 7b:17.
MODELING: Use the two cited initial routes of impurity through liquid. Handles represents fittings mentioned together in the passage. -/

def outside (outer : Prop) (inner : Prop) (handles : Prop) := outer ∧ ¬inner ∧ ¬handles

def inside (outer : Prop) (inner : Prop) (handles : Prop) := outer ∧ inner ∧ handles

theorem routeRecovery (outer : Prop) (inner : Prop) (handles : Prop) : (outside outer inner handles ∨ inside outer inner handles) → (inner ↔ inside outer inner handles) ∧ (¬inner ↔ outside outer inner handles) := by
  unfold outside inside at *
  grind

theorem anomalousReport (outer : Prop) (inner : Prop) (handles : Prop) : ¬(inner ↔ handles) → ¬outside outer inner handles ∧ ¬inside outer inner handles := by
  unfold outside inside at *
  grind

end Talmud.ExteriorAsymmetry
