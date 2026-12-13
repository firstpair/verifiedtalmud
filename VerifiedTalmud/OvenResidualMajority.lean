import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 124a:13. Abaye’s majority rule is compared with four handbreadths for ovens of seven and nine.
MODEL: Use integer handbreadths of a remainder bounded by the oven. Compare the proposed majority test with the fixed four test without assigning a single universal rule.
-/
namespace Talmud.OvenResidualMajority
open Catalog

def test (v : Person) (b : Prop) (n x : Nat) := v=«abaye» ∧ (x≤n ∧ (b ∧ n<2*x ∨ ¬b ∧ 4≤x))

theorem criterion (x : Nat) :
    test «abaye» True 7 x ↔ test «abaye» False 7 x := by
  simp [test] at * <;> omega

theorem boundary (x : Nat) :
    test «abaye» False 9 x ∧ ¬test «abaye» True 9 x ↔ x=4 := by
  simp [test] at * <;> omega

end Talmud.OvenResidualMajority
