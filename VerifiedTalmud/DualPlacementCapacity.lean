import VerifiedTalmud.Catalog

namespace Talmud.DualPlacementCapacity
open Catalog

/- SOURCE: Zevachim 75a:7.
MODELING: Test Rabbi's sufficiency condition for two allocations in one amount, abstracting from the following challenge. -/

def enough (p : Person) (available : Nat) (leftNeed : Nat) (rightNeed : Nat) := p=rabi ∧ leftNeed+rightNeed≤available

theorem feasibleSplit (available : Nat) (leftNeed : Nat) (rightNeed : Nat) : enough rabi available leftNeed rightNeed ↔ ∃ a b : Nat, a+b=available ∧ leftNeed≤a ∧ rightNeed≤b := by
  unfold enough
  constructor
  · intro h; exact ⟨leftNeed,available-leftNeed,by grind⟩
  · rintro ⟨a,b,h⟩; grind

theorem noFlexibility (available : Nat) (leftNeed : Nat) (rightNeed : Nat) : available=leftNeed+rightNeed → ∀ a b, a+b=available → leftNeed≤a → rightNeed≤b → a=leftNeed ∧ b=rightNeed := by
  grind

end Talmud.DualPlacementCapacity
