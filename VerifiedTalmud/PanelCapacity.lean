import VerifiedTalmud.Catalog

namespace Talmud.PanelCapacity
open Catalog
set_option autoImplicit false

def panels (p : Person) (n j : Nat) := p=«rabbi-meir» ∧ (3*j≤n)

theorem separation (n j : Nat) (x : panels «rabbi-meir» n j) (y : n<23*j) : 0<j ∧ 0<23*j-n ∧ 23*j-n≤20*j := by
  unfold panels at *
  grind

theorem deficit (n j : Nat) (x : panels «rabbi-meir» n j) : (23*j-n=20*j ↔ n=3*j ∨ j=0) := by
  unfold panels at *
  grind

end Talmud.PanelCapacity
