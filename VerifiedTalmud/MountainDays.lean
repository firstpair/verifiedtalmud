import VerifiedTalmud.Catalog

namespace Talmud.MountainDays
open Catalog

/- SOURCE: Jerusalem Talmud Horayot 3:5:4.
MODELING: Yohanan’s forty-day narrative before the gift. Count study days, counting each day followed by forgetting once. No quantitative claim about how much was learned. -/

def sequence (p : Person) (studied : Nat) (forgotten : Nat) (remaining : Nat) := p=«moses» ∧ studied+remaining=40 ∧ forgotten=studied

theorem remainingDays (studied : Nat) (forgotten : Nat) (remaining : Nat) : sequence «moses» studied forgotten remaining → forgotten+remaining=40 := by
  unfold sequence at *
  grind

theorem closingBoundary (studied : Nat) (forgotten : Nat) (remaining : Nat) : sequence «moses» studied forgotten remaining → (forgotten=40 ↔ remaining=0) ∧ (remaining=1 → forgotten=39) := by
  unfold sequence at *
  grind

end Talmud.MountainDays
