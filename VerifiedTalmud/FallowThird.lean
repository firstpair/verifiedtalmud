import VerifiedTalmud.Catalog

namespace Talmud.FallowThird
open Catalog
set_option autoImplicit false

def thirds (p : Person) (n r w : Nat) := p=«rava» ∧ (3*n+r=1000 ∧ r<3 ∧ w=0)

theorem allocation (n r w : Nat) (h : thirds «rava» n r w) : n=333 ∧ r=1 ∧ w<n := by
  unfold thirds at *
  grind

theorem exact (n r w k : Nat) (x : thirds «rava» n r w) : 3*k≠1000 ∧ (3*k>1000 ↔ k>n) ∧ n-w=333 := by
  unfold thirds at *
  grind

end Talmud.FallowThird
