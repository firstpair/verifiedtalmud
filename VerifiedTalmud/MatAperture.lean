import VerifiedTalmud.Catalog

namespace Talmud.MatAperture
open Catalog
set_option autoImplicit false

def mat (u e m : Nat) := (0<e ∧ m=7*u+e ∧ u>0)

theorem solid (u e m : Nat) (h : mat u e m) : m-3*u=4*u+e ∧ m-3*u>4*u := by
  unfold mat at *
  grind

theorem suspension (u e m g : Nat) (h : mat u e m) (x : g<3*u) : (10*u≤m+g ↔ 3*u-g≤e) := by
  unfold mat at *
  grind

end Talmud.MatAperture
