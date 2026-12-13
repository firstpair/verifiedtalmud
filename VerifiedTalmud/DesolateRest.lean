import VerifiedTalmud.Catalog

namespace Talmud.DesolateRest
open Catalog
set_option autoImplicit false

def rest (d r n : Nat) := (d≤r ∧ r≤n)

theorem shortfall (d r n : Nat) (h : rest d r n) : n-r≤n-d := by
  unfold rest at *
  grind

theorem allDays (d r n : Nat) (h : rest d r n) (a : d=n) : r=n ∧ n-r=0 := by
  unfold rest at *
  grind

end Talmud.DesolateRest
