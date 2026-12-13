import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 5a:6. The whole-ear reading of the dispute between Rav Huna and Rav Hisda is explained through selecting the tallest ears.
MODEL: Do not assign the readings. For the parable’s whole-ear branch alone represent a maximal choice among three heights, permitting ties.
-/
namespace Talmud.TallestEarSelection
open Catalog

def test (v w : Person) (x y z : Nat) := v=«rav-huna» ∧ w=«rav-chisda» ∧ (y≤x ∧ z≤x)

theorem criterion (x y z : Nat) :
    test «rav-huna» «rav-chisda» x y z ∧ test «rav-huna» «rav-chisda» y x z ↔ x=y ∧ z≤x := by
  simp [test,«rav-huna»,«rav-chisda»] at * <;> grind

theorem boundary (x y z k : Nat) (h : test «rav-huna» «rav-chisda» x y z) :
    test «rav-huna» «rav-chisda» (y+k) x z ↔ x-y≤k := by
  simp [test,«rav-huna»,«rav-chisda»] at * <;> omega

end Talmud.TallestEarSelection
