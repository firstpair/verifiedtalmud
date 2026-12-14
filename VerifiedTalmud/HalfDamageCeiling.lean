import VerifiedTalmud.Catalog

namespace Talmud.HalfDamageCeiling
open Catalog
set_option autoImplicit false

def dayo (j u n : Nat) := (2*j=n ∧ j≤u ∧ u≤j)

theorem ceiling (j u n : Nat) (x : dayo j u n) (h : 0<n) : 2*u=n ∧ u<n := by
  unfold dayo at *
  grind

theorem increment (j u n r : Nat) (x : dayo j u n) : (u+r≤j ↔ r=0) ∧ n-u=j := by
  unfold dayo at *
  grind

end Talmud.HalfDamageCeiling
