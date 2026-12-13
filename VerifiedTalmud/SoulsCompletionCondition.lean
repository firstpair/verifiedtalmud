import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 63b:16. Asi describes exhaustion of the remaining souls as a prerequisite for arrival.
MODEL: Use a finite hypothetical outstanding count and two disjoint cohorts, without assuming any actual number or predicting arrival.
-/
namespace Talmud.SoulsCompletionCondition
open Catalog

def test (v : Person) (waiting first second : Nat) (arrived : Prop) := v=«rabbi-assi» ∧ first+second≤waiting ∧ (arrived → waiting≤first+second)

theorem criterion (w f s : Nat) :
    test «rabbi-assi» w f s True ↔ f+s=w := by
  simp [test] at * <;> grind

theorem boundary (w f s : Nat) (_h : test «rabbi-assi» w f s True) :
    test «rabbi-assi» w f s False ∧ s=w-f := by
  simp [test] at * <;> grind

end Talmud.SoulsCompletionCondition
