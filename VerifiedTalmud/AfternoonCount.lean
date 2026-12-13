import VerifiedTalmud.Catalog

namespace Talmud.AfternoonCount
open Catalog
set_option autoImplicit false

def afternoon (w n : Nat) := (w≤1 ∧ n=9+2+w)

theorem extra (w n : Nat) (x : afternoon w n) : n=12 ↔ w=1 := by
  unfold afternoon at *
  grind

theorem morning (w n : Nat) (x : afternoon w n) (h : n≠12) : n=11 ∧ w=0 := by
  unfold afternoon at *
  grind

end Talmud.AfternoonCount
