import VerifiedTalmud.Catalog

namespace Talmud.LiabilityCount
open Catalog
set_option autoImplicit false

def options (p : Person) (n : Nat) := p=«rava» ∧ (n=1 ∨ n=2)

theorem minimum (n : Nat) (x : options «rava» n) : 0<n ∧ n≤2 := by
  unfold options at *
  grind

theorem distance (n m : Nat) (x : options «rava» n) (y : options «rava» m) (z : n<m) : n+m=3 ∧ m-n=1 := by
  unfold options at *
  grind

end Talmud.LiabilityCount
