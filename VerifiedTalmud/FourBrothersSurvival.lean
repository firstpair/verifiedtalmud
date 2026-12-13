import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 44a:2-5. The four deaths must be drawn from a larger brotherhood and the advice for four assumes adequate means.
MODEL: Count the four deceased among all brothers. Require a surviving brother and capacity to support the four households. Model the stated limit as counsel, not an absolute prohibition.
-/
namespace Talmud.FourBrothersSurvival
open Catalog

def test (n k c : Nat) := k<n ∧ k≤c ∧ k≤4

theorem criterion (n c : Nat) :
    test n 4 c ↔ 5≤n ∧ 4≤c := by
  simp [test] at * <;> omega

theorem boundary (n c : Nat) (h : test n 4 c) :
    ¬test (n+1) 5 (c+1) ∧ 5<n+1 ∧ 5≤c+1 := by
  simp [test] at * <;> omega

end Talmud.FourBrothersSurvival
