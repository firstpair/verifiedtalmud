import VerifiedTalmud.Catalog

namespace Talmud.SeasonalFeed
open Catalog
set_option autoImplicit false

def months (n t : Nat) := (n≤2 ∧ t≤2 ∧ 2+n+2+t=6)

theorem equal (n : Nat) (a : months n n) : n=1 := by
  unfold months at *
  grind

theorem asymmetry (n t : Nat) (a : months n t) (b : n≠t) : (n=0 ∧ t=2) ∨ (n=2 ∧ t=0) := by
  unfold months at *
  grind

end Talmud.SeasonalFeed
