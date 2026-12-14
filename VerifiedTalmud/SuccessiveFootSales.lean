import VerifiedTalmud.Catalog

namespace Talmud.SuccessiveFootSales
open Catalog
set_option autoImplicit false

def shares (p : Person) (t a b : Nat) := p=«rabbi-shimon-b-lakish» ∧ (t=2*a ∧ a=2*b)

theorem residual (t a b : Nat) (x : shares «rabbi-shimon-b-lakish» t a b) : t-(a+b)=b ∧ 4*(a+b)=3*t := by
  unfold shares at *
  grind

theorem unequal (t a b : Nat) (x : shares «rabbi-shimon-b-lakish» t a b) (y : t>0) : b<a ∧ a+b<t ∧ 2*b<t := by
  unfold shares at *
  grind

end Talmud.SuccessiveFootSales
