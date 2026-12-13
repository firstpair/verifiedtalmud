import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 99a:16-17. Two explanations of Rabbi Meir’s result differ over wage accrual and whether existing debt suffices.
MODEL: Hold other elements fixed. Test the two suggested routes, not a final law of betrothal.
-/
namespace Talmud.WageAlternatives
open Catalog

def test (v : Person) (continuous loanWorks : Prop) := v=«rabbi-meir» ∧ (¬continuous ∨ loanWorks)

theorem infer (c l : Prop) (h : test «rabbi-meir» c l) :
    (c → l) ∧ (¬l → ¬c) := by
  simp [test] at * <;> grind

theorem ambiguity :
    test «rabbi-meir» False False ∧ test «rabbi-meir» True True ∧ ¬test «rabbi-meir» True False := by
  simp [test] at * <;> grind

end Talmud.WageAlternatives
