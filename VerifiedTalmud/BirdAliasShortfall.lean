import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 63a:17-18. Rav’s total is twenty-four. The objection reaches twenty-six and Abaye identifies one pair of labels.
MODEL: Model how many independent one-count reductions are needed without supplying the continuation.
-/
namespace Talmud.BirdAliasShortfall
open Catalog

def test (v : Person) (n r : Nat) := v=«rav» ∧ n=24 ∨ v=«abaye» ∧ n+1+r=26

theorem criterion (n r : Nat) (h : test «abaye» n r) :
    test «rav» n r ↔ r=1 := by
  simp [test,«rav»,«abaye»] at * <;> grind

theorem boundary (n : Nat) (h : test «abaye» n 0) :
    n=25 ∧ ¬test «rav» n 0 := by
  simp [test,«rav»,«abaye»] at * <;> grind

end Talmud.BirdAliasShortfall
