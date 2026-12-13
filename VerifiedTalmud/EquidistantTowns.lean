import VerifiedTalmud.Catalog

namespace Talmud.EquidistantTowns
open Catalog
set_option autoImplicit false

def both (p : Person) (left right : Nat) :=
  p = «rabbi-eliezer-b-hyrcanus» ∧ left = right

theorem point (length x : Nat) (inside : x ≤ length) :
    both «rabbi-eliezer-b-hyrcanus» x (length-x) ↔ length = 2*x := by
  unfold both at *
  grind

theorem unique (n x y : Nat) (hx : x ≤ n) (hy : y ≤ n)
    (a : both «rabbi-eliezer-b-hyrcanus» x (n-x)) (b : both «rabbi-eliezer-b-hyrcanus» y (n-y)) : x = y ∧ n % 2 = 0 := by
  unfold both at *
  grind

end Talmud.EquidistantTowns
