import VerifiedTalmud.Catalog

namespace Talmud.PotBreadThreshold
open Catalog
set_option autoImplicit false

def early (x y : Nat) := (0<y ∧ 3*x<y)

theorem last (x y : Nat) (h : early x y) : x≤(y-1)/3 ∧ x<y := by
  unfold early at *
  grind

theorem crossing (x y : Nat) (h : early x y) (k : ¬early (x+1) y) : 1≤y-3*x ∧ y-3*x≤3 := by
  unfold early at *
  grind

end Talmud.PotBreadThreshold
