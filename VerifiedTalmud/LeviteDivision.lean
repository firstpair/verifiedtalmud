import VerifiedTalmud.Catalog

namespace Talmud.LeviteDivision
open Catalog
set_option autoImplicit false

def placements (p : Person) (n s t : Nat) := p=«shimon-bar-yochai» ∧ (s≤n ∧ (t=n-s ∨ t=n))

theorem difference (n s t : Nat) (h : placements «shimon-bar-yochai» n s t) (x : t<n) : s>0 ∧ s+t=n := by
  unfold placements at *
  grind

theorem coincide (n s : Nat) (x : s≤n) : (n-s=n ↔ s=0) ∧ placements «shimon-bar-yochai» n s n ∧ placements «shimon-bar-yochai» n s (n-s) := by
  unfold placements at *
  grind

end Talmud.LeviteDivision
