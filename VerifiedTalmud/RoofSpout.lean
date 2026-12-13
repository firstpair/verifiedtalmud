import VerifiedTalmud.Catalog

namespace Talmud.RoofSpout
open Catalog
set_option autoImplicit false

def move (p : Person) (x y : Nat) := p=«shmuel-(amora)» ∧ x=y

theorem through (x y z : Nat) (a : move «shmuel-(amora)» x y) : move «shmuel-(amora)» y z ↔ move «shmuel-(amora)» x z := by
  unfold move at *
  grind

theorem forbidden (x y z : Nat) (a : ¬move «shmuel-(amora)» x z) : ¬move «shmuel-(amora)» x y ∨ ¬move «shmuel-(amora)» y z := by
  unfold move at *
  grind

end Talmud.RoofSpout
