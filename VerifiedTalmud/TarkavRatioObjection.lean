import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 90a:2. The objection compares confusion of two qab with three to confusion of one with one and a half.
MODEL: Measure in half qab. Test the rejected one-third discrepancy and the revised comparison.
-/
namespace Talmud.TarkavRatioObjection
open Catalog

def test (a b : Nat) := a<b ∧ 3*(b-a)=b

theorem criterion (a b : Nat) :
    test (2*a) (2*b) ↔ test a b := by
  simp [test] at * <;> grind

theorem boundary :
    test 4 6 ∧ test 2 3 ∧ ¬test 3 4 ∧ 4*(4-3)=4 := by
  simp [test] at * <;> grind

end Talmud.TarkavRatioObjection
