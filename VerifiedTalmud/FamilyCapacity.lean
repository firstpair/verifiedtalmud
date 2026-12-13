import VerifiedTalmud.Catalog

namespace Talmud.FamilyCapacity
open Catalog
set_option autoImplicit false

def support (p : Person) (r x y : Nat) := p=«rava» ∧ (x+y≤r)

theorem slack (r x y : Nat) (x1 : support «rava» r x y) (z : Nat) : support «rava» r x (y+z) ↔ z≤r-x-y := by
  unfold support at *
  grind

theorem joint (r x y : Nat) (x1 : support «rava» r x 0) (y1 : support «rava» r 0 y) : ¬support «rava» r x y ↔ r-x<y ∧ r-y<x := by
  unfold support at *
  grind

end Talmud.FamilyCapacity
