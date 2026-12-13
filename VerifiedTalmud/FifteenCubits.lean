import VerifiedTalmud.Catalog

namespace Talmud.FifteenCubits
open Catalog
set_option autoImplicit false

def works (p : Person) (gap board : Nat) :=
  p = «rav-yehudah-b-yechezkel» ∧ gap + board = 5 ∧ gap < board

theorem minimum (x b : Nat) (h : works «rav-yehudah-b-yechezkel» x b) :
    3 ≤ b ∧ (b=3 ↔ x=2) := by
  unfold works at *
  grind

theorem split (x b : Nat) (h : works «rav-yehudah-b-yechezkel» x b) (small : b=3) :
    b < 2*x ∧ 2*x < 2*b := by
  unfold works at *
  grind

end Talmud.FifteenCubits
