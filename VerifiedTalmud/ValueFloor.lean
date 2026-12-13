import VerifiedTalmud.Catalog

namespace Talmud.ValueFloor
open Catalog
set_option autoImplicit false

def below (p : Person) (u v : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (0<u ∧ v<u)

theorem join (u a b : Nat) (x : below «rabbi-yochanan-b-napacha» u a) (y : below «rabbi-yochanan-b-napacha» u b) (h : ¬below «rabbi-yochanan-b-napacha» u (a+b)) : 0<a ∧ 0<b ∧ u-a≤b := by
  unfold below at *
  grind

theorem next (u v : Nat) (x : below «rabbi-yochanan-b-napacha» u v) : ¬below «rabbi-yochanan-b-napacha» u (v+1) ↔ v+1=u := by
  unfold below at *
  grind

end Talmud.ValueFloor
