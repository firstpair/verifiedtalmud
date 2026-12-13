import VerifiedTalmud.Catalog

namespace Talmud.FastAcceptance
open Catalog
set_option autoImplicit false

def shortfall (a n : Nat) := (a≤n ∧ 2*a≤n)

theorem switch (a n : Nat) (h : shortfall a n) : ¬ shortfall (a+1) n ↔ n≤2*a+1 := by
  unfold shortfall at *
  grind

theorem minimum (a n : Nat) (x : shortfall a n) : a≤n-a ∧ (shortfall a (n+1)) := by
  unfold shortfall at *
  grind

end Talmud.FastAcceptance
