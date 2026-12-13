import VerifiedTalmud.Catalog

namespace Talmud.ProverbRates
open Catalog
set_option autoImplicit false

def rates (p : Person) (t s a b : Nat) := p=«king-solomon» ∧ a=3000*t ∧ b=1005*s

theorem difference (t s a b : Nat) (h : rates «king-solomon» t s a b) : (b>a ↔ 201*s>600*t) ∧ (a=b ↔ 200*t=67*s) := by
  unfold rates at *
  grind

theorem triple (t a b : Nat) (h : rates «king-solomon» t (3*t) a b) : b-a=15*t ∧ (a<b ↔ 0<t) := by
  unfold rates at *
  grind

end Talmud.ProverbRates
