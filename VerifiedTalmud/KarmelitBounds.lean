import VerifiedTalmud.Catalog

namespace Talmud.KarmelitBounds
open Catalog
set_option autoImplicit false

def fits (width height : Person) (w z : Nat) :=
  width = «rabbi-yochanan-b-napacha» ∧ height = «rav-sheshet» ∧ 4 ≤ w ∧ z ≤ 10

theorem preserve (a b x y : Nat) (h : fits «rabbi-yochanan-b-napacha» «rav-sheshet» a x) (w : a ≤ b) (z : y ≤ x) :
    fits «rabbi-yochanan-b-napacha» «rav-sheshet» b y := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rav-sheshet» := by decide
  unfold fits at *
  grind

theorem trade (w z n : Nat) (h : fits «rabbi-yochanan-b-napacha» «rav-sheshet» w z) :
    ¬fits «rabbi-yochanan-b-napacha» «rav-sheshet» (w+n) (z+n) ↔ 10-z < n := by
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rav-sheshet» := by decide
  unfold fits at *
  grind

end Talmud.KarmelitBounds
