import VerifiedTalmud.Catalog

namespace Talmud.FodderThird
open Catalog
set_option autoImplicit false

def fodder (p : Person) (grown total : Nat) :=
  p = «shimon-bar-yochai» ∨ (p = «rabbi-yehudah-b-ilai» ∧ 3*grown < total)

theorem firstSplit (x n : Nat) :
    (fodder «rabbi-yehudah-b-ilai» x n ∧ ¬fodder «rabbi-yehudah-b-ilai» (x+1) n) ↔
    3*x < n ∧ n ≤ 3*x+3 := by
  have distinct : «shimon-bar-yochai» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold fodder at *
  grind

theorem later (x n d : Nat) (h : ¬fodder «rabbi-yehudah-b-ilai» x n) :
    fodder «shimon-bar-yochai» (x+d) n ∧ ¬fodder «rabbi-yehudah-b-ilai» (x+d) n := by
  have distinct : «shimon-bar-yochai» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold fodder at *
  grind

end Talmud.FodderThird
