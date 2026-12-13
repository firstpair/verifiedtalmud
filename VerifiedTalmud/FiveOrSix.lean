import VerifiedTalmud.Catalog

namespace Talmud.FiveOrSix
open Catalog
set_option autoImplicit false

def inventory (p : Person) (n m : Nat) := p=«rava» ∧ (m≤n)

theorem contradiction (n : Nat) (x : inventory «rava» n 6) : 5<n ∧ ¬ inventory «rava» 5 6 := by
  unfold inventory at *
  grind

theorem restricted (n m : Nat) (x : inventory «rava» n 6) (y : m≤5) : inventory «rava» n m ∧ m<n := by
  unfold inventory at *
  grind

end Talmud.FiveOrSix
