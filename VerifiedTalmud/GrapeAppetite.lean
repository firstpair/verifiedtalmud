import VerifiedTalmud.Catalog

namespace Talmud.GrapeAppetite
open Catalog
set_option autoImplicit false

def compatible (g w d r : Nat) := (w≤g ∧ g≤d ∧ w≤r ∧ r≤d)

theorem bracket (g w d r : Nat) (x : compatible g w d r) : g-r≤g-w ∧ r-g≤d-g := by
  unfold compatible at *
  grind

theorem indeterminate (g w d : Nat) (h : w<g) (k : g<d) : compatible g w d w ∧ compatible g w d g ∧ compatible g w d d := by
  unfold compatible at *
  grind

end Talmud.GrapeAppetite
