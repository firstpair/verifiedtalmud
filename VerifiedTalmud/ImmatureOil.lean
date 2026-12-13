import VerifiedTalmud.Catalog

namespace Talmud.ImmatureOil
open Catalog
set_option autoImplicit false

def unripe (p : Person) (x y : Nat) := p=«rav-yirmeyah-b-abba» ∧ (3*x<y)

theorem next (x y : Nat) (h : unripe «rav-yirmeyah-b-abba» x y) : (¬unripe «rav-yirmeyah-b-abba» (x+1) y ↔ y≤3*x+3) ∧ 0<y-x := by
  unfold unripe at *
  grind

theorem scale (x y a b : Nat) (x1 : unripe «rav-yirmeyah-b-abba» x y) (x2 : unripe «rav-yirmeyah-b-abba» a b) : unripe «rav-yirmeyah-b-abba» (x+a) (y+b) ∧ 3*(x+a)+2≤y+b := by
  unfold unripe at *
  grind

end Talmud.ImmatureOil
