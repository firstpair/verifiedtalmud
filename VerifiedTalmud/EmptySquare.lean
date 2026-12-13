import VerifiedTalmud.Catalog

namespace Talmud.EmptySquare
open Catalog
set_option autoImplicit false

/- Leave the residual fraction unconverted. Use the same small
   units for the stipulated side and for measured lengths. -/
def square (p : Person) (limit width length : Nat) :=
  p = «rabbi-akiva» ∧ width = limit ∧ length = limit

theorem perimeter (s a b : Nat) (h : a ≤ s) (k : b ≤ s) :
    square «rabbi-akiva» s a b ↔ 2*(a+b) = 4*s := by
  simp [square]
  omega

theorem perimeter_alone (s : Nat) (h : 1 < s) :
    ∃ a b : Nat, 0 < a ∧ 0 < b ∧ 2*(a+b) = 4*s ∧ ¬square «rabbi-akiva» s a b := by
  refine ⟨s-1,s+1,?_⟩
  simp [square]
  omega

end Talmud.EmptySquare
