import VerifiedTalmud.Catalog

namespace Talmud.JubileeService
open Catalog
set_option autoImplicit false

def free (y j d : Nat) := (j≤y ∨ d≤y)

theorem first (y j d : Nat) : free y j d ↔ min j d≤y := by
  unfold free at *
  grind

theorem delay (y j d : Nat) (x : free y j d) : (¬free y (j+1) d ↔ y=j ∧ j<d) := by
  unfold free at *
  grind

end Talmud.JubileeService
