import VerifiedTalmud.Catalog

namespace Talmud.IndirectForce
open Catalog
set_option autoImplicit false

def shift (p : Person) (a b x y : Nat) := p=«rav-ashi» ∧ (x=2*a ∧ y=b)

theorem unequal (a b x y : Nat) (h : shift «rav-ashi» a b x y) (k : 0<b) : x+y<2*(a+b) ∧ 2*(a+b)-(x+y)=b := by
  unfold shift at *
  grind

theorem coincidence (a b x y : Nat) (h : shift «rav-ashi» a b x y) : x=y ↔ b=2*a := by
  unfold shift at *
  grind

end Talmud.IndirectForce
