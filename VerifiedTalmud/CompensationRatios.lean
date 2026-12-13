import VerifiedTalmud.Catalog

namespace Talmud.CompensationRatios
open Catalog
set_option autoImplicit false

def compare (p : Person) (x y : Nat) := p=«rabbi-yose-hagelili» ∧ y=100*x

theorem double (x y : Nat) (h : compare «rabbi-yose-hagelili» x y) : 2*y=200*x ∧ 4*y=400*x := by
  unfold compare at *
  grind

theorem balance (x y a b : Nat) (h : compare «rabbi-yose-hagelili» x y) : 200*a+400*b=y ↔ x=2*a+4*b := by
  unfold compare at *
  grind

end Talmud.CompensationRatios
