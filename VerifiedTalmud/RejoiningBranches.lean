import VerifiedTalmud.Catalog

namespace Talmud.RejoiningBranches
open Catalog

/- SOURCE: Chullin 58b:9–10.
MODELING: Compare the rejoining requirement plus the indicated upper measure with the alternative lower measure. No assignment of the two positions to the named pair. -/

def strict (rejoins : Prop) (meetsUpper : Prop) := rejoins ∧ meetsUpper

def alternative (meetsLower : Prop) := meetsLower

theorem unjoinedCase (rejoins : Prop) (meetsUpper : Prop) (meetsLower : Prop) : ¬rejoins → (¬(strict rejoins meetsUpper ↔ alternative meetsLower) ↔ meetsLower) := by
  unfold strict alternative at *
  grind

theorem equalMeasurements (rejoins : Prop) (meetsUpper : Prop) (meetsLower : Prop) : meetsUpper → meetsLower → ((strict rejoins meetsUpper ↔ alternative meetsLower) ↔ rejoins) := by
  unfold strict alternative at *
  grind

end Talmud.RejoiningBranches
