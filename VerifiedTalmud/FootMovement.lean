import VerifiedTalmud.Catalog

namespace Talmud.FootMovement
open Catalog
set_option autoImplicit false

def feet (p : Person) (n : Nat) (j d : Prop) := p=«rav-huna» ∧ ((j ↔ n=2) ∧ (d ↔ n=1))

theorem exclusive (n : Nat) (j d : Prop) (x : feet «rav-huna» n j d) (h : n≤2) : ¬(j ∧ d) ∧ (j ∨ d ↔ 0<n) := by
  unfold feet at *
  grind

theorem sequence (a b : Nat) (x : feet «rav-huna» a False True) (y : feet «rav-huna» b False True) : feet «rav-huna» (a+b) True False ∧ a≠a+b := by
  unfold feet at *
  grind

end Talmud.FootMovement
