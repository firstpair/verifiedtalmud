import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 102b:18-20. Abaye appeals to cushioning and Rava distinguishes leather from cloth to reconcile the Yom Kippur reports.
MODEL: In this class of footwear compare the proposed grounds of restriction. Do not extrapolate to other pleasures.
-/
namespace Talmud.AnpileyaComparison
open Catalog

def test (v : Person) (c l : Prop) := v=«abaye» ∧ c ∨ v=«rava» ∧ l

theorem criterion (c l : Prop) :
    (test «abaye» c l ↔ test «rava» c l) ↔ (c ↔ l) := by
  simp [test,«abaye»,«rava»] at * <;> grind

theorem boundary (c l d : Prop) (h : test «abaye» c l) (q : ¬test «abaye» d l) :
    c ∧ ¬d ∧ ((test «rava» c l ∧ test «rava» d l) ∨ (¬test «rava» c l ∧ ¬test «rava» d l)) := by
  simp [test,«abaye»,«rava»] at * <;> grind

end Talmud.AnpileyaComparison
