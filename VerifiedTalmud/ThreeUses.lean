import VerifiedTalmud.Catalog

namespace Talmud.ThreeUses
open Catalog

/- SOURCE: Chullin 115b:6.
MODELING: Allocate the three occurrences among the three distinct prohibitions taught by the school, requiring each use to receive at least one. -/

def allocation (eat : Nat) (benefit : Nat) (cook : Nat) := eat+benefit+cook=3 ∧ 0<eat ∧ 0<benefit ∧ 0<cook

theorem uniqueAllocation (eat : Nat) (benefit : Nat) (cook : Nat) : allocation eat benefit cook → eat=1 ∧ benefit=1 ∧ cook=1 := by
  unfold allocation at *
  grind

theorem exhaustion (eat : Nat) (benefit : Nat) (cook : Nat) : ∀ n : Nat, 0<n → eat+benefit+cook+n=3 → eat=0 ∨ benefit=0 ∨ cook=0 := by
  grind

end Talmud.ThreeUses
