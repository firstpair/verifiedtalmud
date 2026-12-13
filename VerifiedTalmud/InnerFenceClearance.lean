import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kilayim 4:1:8. Rabbi Yudan’s inner fence case tests the three-handbreadth space for sowing.
MODEL: Measure gaps between fences in whole handbreadths. Assume both sides independently meet all other conditions when inserting a third line.
-/
namespace Talmud.InnerFenceClearance
open Catalog

def test (v : Person) (d : Nat) := v=«rabbi-yudan» ∧ (3≤d)

theorem criterion (d x : Nat) :
    test «rabbi-yudan» x ∧ test «rabbi-yudan» (d-x) ↔ 3≤x ∧ x+3≤d := by
  simp [test] at * <;> omega

theorem boundary (d : Nat) :
    test «rabbi-yudan» (d/2) ∧ test «rabbi-yudan» (d-d/2) ↔ 6≤d := by
  simp [test] at * <;> omega

end Talmud.InnerFenceClearance
