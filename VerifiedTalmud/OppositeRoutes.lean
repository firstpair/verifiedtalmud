import VerifiedTalmud.Catalog

namespace Talmud.OppositeRoutes
open Catalog
set_option autoImplicit false

def opposite (p : Person) (x y : Nat) := p=«rav-huna-b-r-yehoshua» ∧ 0<x ∧ 0<y ∧ x+y=4

theorem recover (x y : Nat) (a : opposite «rav-huna-b-r-yehoshua» x y) : y=4-x ∧ (x=y ↔ x=2) := by
  unfold opposite at *
  grind

theorem order (x y u v : Nat) (a : opposite «rav-huna-b-r-yehoshua» x y) (b : opposite «rav-huna-b-r-yehoshua» u v) : (x<u ↔ v<y) ∧ (x=u ↔ y=v) := by
  unfold opposite at *
  grind

end Talmud.OppositeRoutes
