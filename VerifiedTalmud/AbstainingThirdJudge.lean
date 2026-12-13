import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 3:9:1. An undecided third judge leads to enlargement even when the other two agree.
MODEL: Consider the three-member configurations with at most one abstention. For an ordinary decision require all three votes and a majority for one side. Let a and b count votes, u undecided.
-/
namespace Talmud.AbstainingThirdJudge
open Catalog

def test (a b u : Nat) := a+b+u=3 ∧ u=0 ∧ (2≤a ∨ 2≤b)

theorem criterion (a b u : Nat) (h : a+b+u=3) (q : u≤1) :
    (¬test a b u ↔ u=1) ∧ (test a b u → ¬(2≤a ∧ 2≤b)) := by
  simp [test] at * <;> grind

theorem boundary (a b : Nat) (h : a+b=2) :
    test (a+1) b 0 ∧ test a (b+1) 0 ∧ ((2≤a+1 ↔ 2≤a) ↔ a≠1) := by
  simp [test] at * <;> grind

end Talmud.AbstainingThirdJudge
