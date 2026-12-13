import VerifiedTalmud.Catalog

namespace Talmud.PreparationGaps
open Catalog
set_option autoImplicit false

def permits (p : Person) (d : Nat) (n : Prop) := 2≤d ∧ d≤4 ∧ (p=«rav-huna» ∨ p=«rav-chisda» ∧ n ∨ p=«rav-yeimar» ∧ d<4)

theorem ordinary (d : Nat) : (permits «rav-huna» d False ∧ ¬permits «rav-yeimar» d False) ↔ d=4 := by
  have a : «rav-yeimar» ≠ «rav-huna» := by decide
  unfold permits
  grind

theorem necessity (d : Nat) (n : Prop) (h : permits «rav-huna» d n) : (permits «rav-chisda» d n ↔ n) := by
  have a : «rav-chisda» ≠ «rav-huna» := by decide
  have b : «rav-chisda» ≠ «rav-yeimar» := by decide
  unfold permits at *
  grind

end Talmud.PreparationGaps
