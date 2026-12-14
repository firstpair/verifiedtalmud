import VerifiedTalmud.Catalog

namespace Talmud.ParallelOppressionCounts
open Catalog
set_option autoImplicit false

def count (v o g r : Nat) := (g≤1 ∧ r≤1 ∧ v=2+g ∧ o=2+r)

theorem initial (v o g r : Nat) (x : count v o g r) (a : v=3) (b : o=2) : g=1 ∧ r=0 := by
  unfold count at *
  grind

theorem uniform (v o g r : Nat) (x : count v o g r) : (v=o ↔ g=r) ∧ (v+o=6 ↔ g=1 ∧ r=1) := by
  unfold count at *
  grind

end Talmud.ParallelOppressionCounts
