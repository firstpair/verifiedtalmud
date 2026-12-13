import VerifiedTalmud.Catalog

namespace Talmud.ClothRequirement
open Catalog

/- SOURCE: Jerusalem Talmud Niddah 2:4:3.
MODELING: Model the two-cloth allocation for each occasion and the corrected alternative of later inspection by light. Count distinct allocations in the first branch only. Leave subsequent evidentiary questions aside. -/

def covered (uses : Nat) (cloths : Nat) (checked : Prop) := 2*uses≤cloths ∨ checked

theorem marginalOccasion (uses : Nat) (cloths : Nat) (checked : Prop) : covered uses cloths checked ∧ ¬covered (uses+1) cloths checked ↔ ¬checked ∧ (cloths=2*uses ∨ cloths=2*uses+1) := by
  unfold covered at *
  grind

theorem poolingAllocations (uses : Nat) (cloths more extra : Nat) (checked : Prop) : covered uses cloths checked → covered more extra checked → covered (uses+more) (cloths+extra) checked := by
  unfold covered at *
  grind

end Talmud.ClothRequirement
