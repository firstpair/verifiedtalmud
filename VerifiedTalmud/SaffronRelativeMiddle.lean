import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 20a:18-20. Abaye locates the middle leaf of the middle layer among three of each.
MODEL: Compare the lower member of the upper pair with the upper member of the lower pair on both axes. A coordinate passes when equally far from the two extremes numbered one and three.
-/
namespace Talmud.SaffronRelativeMiddle
open Catalog

def test (v : Person) (x y : Nat) := v=«abaye» ∧ (1≤x ∧ x≤3 ∧ 1≤y ∧ y≤3 ∧ x-1=3-x ∧ y-1=3-y)

theorem criterion (x y : Nat) :
    test «abaye» x y ↔ x=2 ∧ y=2 := by
  simp [test] at * <;> grind

theorem boundary (x y : Nat) (h : 1≤x) (k : 1≤y) :
    (x+y=4 ∧ ¬test «abaye» x y) ↔ (x=1 ∧ y=3 ∨ x=3 ∧ y=1) := by
  simp [test] at * <;> grind

end Talmud.SaffronRelativeMiddle
