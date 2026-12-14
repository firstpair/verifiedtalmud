import VerifiedTalmud.Catalog

namespace Talmud.FlaxProcessing
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 2:1:3.
MODELING: Count units within a flax lot, assuming each unit is either cleansed or uncleansed. Use the reported definition for this particular exclusion only. -/

def lot (raw : Nat) (cleaned : Nat) (excluded : Nat) := cleaned≤raw ∧ excluded=raw-cleaned

theorem residualCategory (raw : Nat) (cleaned : Nat) (excluded : Nat) : lot raw cleaned excluded → (excluded=0 ↔ cleaned=raw) := by
  unfold lot at *
  grind

theorem lotComparison (raw : Nat) (cleaned : Nat) (excluded : Nat) : lot raw cleaned excluded → ∀ c e : Nat, lot raw c e → (excluded<e ↔ c<cleaned) := by
  unfold lot at *
  grind

end Talmud.FlaxProcessing
