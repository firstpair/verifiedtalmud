import VerifiedTalmud.Catalog

namespace Talmud.HandfulShares
open Catalog
set_option autoImplicit false

def allocation (p : Person) (h x y : Nat) := p=«rav-pappa» ∧ h=2*x ∧ h=3*y

theorem gap (h x y : Nat) (a : allocation «rav-pappa» h x y) : 6*(x-y)=h ∧ 2*(x-y)=y := by
  unfold allocation at *
  grind

theorem conflict (h x y : Nat) (a : allocation «rav-pappa» h x y) (b : 0<h) : y<x ∧ 2*y<h ∧ 2*x=h := by
  unfold allocation at *
  grind

end Talmud.HandfulShares
