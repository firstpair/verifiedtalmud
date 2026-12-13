import VerifiedTalmud.Catalog

namespace Talmud.GeeseMarket
open Catalog
set_option autoImplicit false

def market (p : Person) (a b : Nat) := p=«rav-huna» ∧ (a≥100 ∧ b<1)

theorem drop (a b : Nat) (h : market «rav-huna» a b) : b=0 ∧ a-b≥100 := by
  unfold market at *
  grind

theorem budget (a b k : Nat) (h : market «rav-huna» a b) (x : 0<k) (y : k≤100) : k≤a ∧ b<k := by
  unfold market at *
  grind

end Talmud.GeeseMarket
