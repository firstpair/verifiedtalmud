import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 29a:16. Two agreeing judges can decide against a dissent but not alongside an undecided colleague.
MODEL: Fix three panel members and record affirmative, negative and uncertain counts. A complete majority requires no uncertain member.
-/
namespace Talmud.UncertainJudgeMajority
open Catalog

def test (a b u : Nat) := a+b+u=3 ∧ u=0 ∧ b<a

theorem criterion (a b u : Nat) (q : a+b+u=3) :
    (test a b u ∨ test b a u) ↔ u=0 := by
  simp [test] at * <;> grind

theorem boundary (a b u : Nat) (q : a+b+u=3) :
    2≤a ∧ ¬test a b u ↔ a=2 ∧ b=0 ∧ u=1 := by
  simp [test] at * <;> grind

end Talmud.UncertainJudgeMajority
