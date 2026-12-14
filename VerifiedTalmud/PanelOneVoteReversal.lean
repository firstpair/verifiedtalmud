import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 40a:14. A panel split thirty-six to thirty-five against acquittal keeps deliberating until a judge changes sides.
MODEL: Fix seventy-one votes and transfer votes only toward acquittal, without rules for other judicial outcomes.
-/
namespace Talmud.PanelOneVoteReversal
open Catalog

def test (a b k : Nat) := a+b=71 ∧ k≤b ∧ b-k<a+k

theorem criterion (a b k : Nat) (q : a+b=71) (r : b=a+1) :
    test a b k ↔ 1≤k ∧ k≤36 := by
  simp [test] at * <;> grind

theorem boundary (a b : Nat) :
    ¬test a b 0 ∧ test a b 1 ↔ a=35 ∧ b=36 := by
  simp [test] at * <;> grind

end Talmud.PanelOneVoteReversal
