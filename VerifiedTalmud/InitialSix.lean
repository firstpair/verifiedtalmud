import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 9b:5-8. Rav Yehuda excludes the first six clauses from the general reciprocal example under marriage.
MODEL: Index the fifteen cases in order and test only this proposed restriction.
-/
namespace Talmud.InitialSix
open Catalog

def test (v : Person) (i : Nat) := v=«rav-yehudah-b-yechezkel» ∧ 6<i ∧ i≤15

theorem count (i : Nat) :
    test «rav-yehudah-b-yechezkel» i ↔ 1≤i-6 ∧ i-6≤9 := by
  simp [test] at * <;> omega

theorem span (i j : Nat) (h : test «rav-yehudah-b-yechezkel» i) (k : test «rav-yehudah-b-yechezkel» j) :
    j-i≤8 ∧ (j-i=8 ↔ i=7 ∧ j=15) := by
  simp [test] at * <;> omega

end Talmud.InitialSix
