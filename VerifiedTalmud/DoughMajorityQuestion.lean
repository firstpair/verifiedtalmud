import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Challah 1:1:17. Rabbi Yehoshua the Southerner asks about cancellation after recombining mixed and separate doughs.
MODEL: Test the proposed majority argument for one grain by amounts. Combining like portions for this comparison is hypothetical, not a resolution.
-/
namespace Talmud.DoughMajorityQuestion
open Catalog

def test (v : Person) (x y r : Nat) := v=«rebbi-joshua-the-southerner» ∧ (x+y<r)

theorem criterion (x y r : Nat) :
    test «rebbi-joshua-the-southerner» x 0 r ∧ test «rebbi-joshua-the-southerner» 0 y r ∧ ¬test «rebbi-joshua-the-southerner» x y r ↔ x<r ∧ y<r ∧ r≤x+y := by
  simp [test] at * <;> grind

theorem boundary (x r : Nat) (h : test «rebbi-joshua-the-southerner» x 0 r) :
    ¬test «rebbi-joshua-the-southerner» x (r-x) r ∧ test «rebbi-joshua-the-southerner» x (r-x-1) r := by
  simp [test] at * <;> grind

end Talmud.DoughMajorityQuestion
