import VerifiedTalmud.Catalog
/-! 1:1:2. Compare the two proposals for the boundary between a roof and an adjacent courtyard at unequal heights. -/
namespace Talmud.HigherCourtyard
open Catalog

def compel (p : Person) (yard roof : Nat) :=
  (p = «rebbi-nasa» ∧ yard < roof) ∨ (p = «rabbi-yochanan-b-napacha» ∧ roof < yard)
theorem exclusive (x y : Nat) :
    ¬ (compel «rebbi-nasa» x y ∧ compel «rabbi-yochanan-b-napacha» x y) := by
  simp [compel,«rebbi-nasa»,«rabbi-yochanan-b-napacha»]; omega
theorem complete (x y : Nat) :
    (compel «rebbi-nasa» x y ∨ compel «rabbi-yochanan-b-napacha» x y) ↔ x ≠ y := by
  simp [compel,«rebbi-nasa»,«rabbi-yochanan-b-napacha»]; omega

end Talmud.HigherCourtyard
