import VerifiedTalmud.Catalog

namespace Talmud.RescueReserve
open Catalog
set_option autoImplicit false

def reserve (n r : Nat) := (r=max 1 n)

theorem fast (n r : Nat) (h : reserve n r) : (n<r ↔ n=0) ∧ r≤n+1 := by
  unfold reserve at *
  grind

theorem opening (n r : Nat) (h : reserve n r) : (r=3 ↔ n=3) ∧ (r=1 ↔ n≤1) := by
  unfold reserve at *
  grind

end Talmud.RescueReserve
