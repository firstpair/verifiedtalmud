import VerifiedTalmud.Catalog

namespace Talmud.DeliveryPair
open Catalog
set_option autoImplicit false

def pair (p : Person) (x y : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (x=2 ∧ y=3 ∨ x=3 ∧ y=2)

theorem resolve (x y : Nat) (x₁ : pair «rabbi-yochanan-b-napacha» x y) (y₁ : x≤2) : y=3 ∧ y=x+1 := by
  unfold pair at *
  grind

theorem ambiguity (x y : Nat) (h : pair «rabbi-yochanan-b-napacha» x y) (n : Nat) (x₁ : 3≤n) : pair «rabbi-yochanan-b-napacha» y x ∧ x≤n ∧ y≤n ∧ x≠y := by
  unfold pair at *
  grind

end Talmud.DeliveryPair
