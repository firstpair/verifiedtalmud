import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 15:3:7. Joshua ben Korḥa limits pledged security to the debt.
MODEL: Value two pledged items and any repayment in the same whole units. Compare the outstanding debt rather than the original face amount.
-/
namespace Talmud.SecurityVersusDebt
open Catalog

def test (v : Person) (debt paid first second : Nat) := v=«rabbi-yehoshua-b-korha» ∧ first+second≤debt-paid

theorem criterion (d p a b : Nat) (_h : test «rabbi-yehoshua-b-korha» d p a b) (_m : 0<a+b) :
    p≤d ∧ b≤d-p-a := by
  simp [test] at * <;> grind

theorem boundary (d p a b k : Nat) (_h : test «rabbi-yehoshua-b-korha» d p a b) (_m : 0<a+b) :
    test «rabbi-yehoshua-b-korha» d (p+k) a b ↔ k≤d-p-(a+b) := by
  simp [test] at * <;> grind

end Talmud.SecurityVersusDebt
