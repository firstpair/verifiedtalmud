import VerifiedTalmud.Catalog

namespace Talmud.NeighborDiscount
open Catalog

/- SOURCE: Bava Metzia 108a:13.
MODELING: Use the one-hundred purchase and two-hundred valuation. Universal means the discount was available to everyone. -/

def amount (due : Nat) (universal : Prop) := (universal → due=100) ∧ (¬universal → due=200)

theorem affordability (due : Nat) (funds : Nat) (universal : Prop) : amount due universal → 100≤funds → funds<200 → (due≤funds ↔ universal) := by
  unfold amount at *
  grind

theorem extraResources (due : Nat) (funds : Nat) (universal : Prop) : amount due universal → funds<100 → ¬universal → due-funds=(100-funds)+100 := by
  unfold amount at *
  grind

end Talmud.NeighborDiscount
