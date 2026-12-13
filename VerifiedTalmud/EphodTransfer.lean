import VerifiedTalmud.Catalog

namespace Talmud.EphodTransfer
open Catalog
set_option autoImplicit false

def stones (p : Person) (k x y : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (x=23+k ∧ y+k=27)

theorem split (k x y : Nat) (h : stones «rabbi-yochanan-b-napacha» k x y) : x+y=50 ∧ (x=y ↔ k=2) := by
  unfold stones at *
  grind

theorem overshoot (k x y : Nat) (h : stones «rabbi-yochanan-b-napacha» k x y) : (x>y ↔ k>2) ∧ (k=2 → x=25 ∧ y=25) := by
  unfold stones at *
  grind

end Talmud.EphodTransfer
