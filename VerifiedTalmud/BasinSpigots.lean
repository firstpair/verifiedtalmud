import VerifiedTalmud.Catalog

namespace Talmud.BasinSpigots
open Catalog
set_option autoImplicit false

def capacity (p : Person) (n r : Nat) := p=«ben-qatin» ∧ n≤12*r

theorem last (n r : Nat) : (capacity «ben-qatin» n (r+1) ∧ ¬capacity «ben-qatin» n r) ↔ 12*r<n ∧ n≤12*r+12 := by
  unfold capacity at *
  grind

theorem unused (n r : Nat) (x : capacity «ben-qatin» n (r+1)) (k : ¬capacity «ben-qatin» n r) : 12*(r+1)-n<12 ∧ (12*(r+1)-n=0 ↔ n=12*r+12) := by
  unfold capacity at *
  grind

end Talmud.BasinSpigots
