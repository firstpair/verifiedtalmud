import VerifiedTalmud.Catalog

namespace Talmud.YokePrice
open Catalog
set_option autoImplicit false

def price (p : Person) (y : Nat) := p=«rabbi-yehudah-b-ilai» ∧ (y<200)

theorem surplus (y : Nat) (x : price «rabbi-yehudah-b-ilai» y) : 0<200-y ∧ y+(200-y)=200 := by
  unfold price at *
  grind

theorem bundle (y c : Nat) (x : price «rabbi-yehudah-b-ilai» y) : (200≤y+c ↔ 200-y≤c) ∧ (200=y+c ↔ 200-y=c) := by
  unfold price at *
  grind

end Talmud.YokePrice
