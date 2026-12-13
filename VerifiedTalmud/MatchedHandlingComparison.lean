import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 50a:13-14. Rava’s initial comparison fails until his son accounts for earlier handling of the submitted sample.
MODEL: Test the explanatory logic with a hypothetical additive effect of handling on an observation score. This is no empirical calibration.
-/
namespace Talmud.MatchedHandlingComparison
open Catalog

def test (v : Person) (original sample earlier later : Nat) := v=«rava» ∧ original+earlier=sample+later

theorem criterion (o s a b : Nat) (_h : test «rava» o s a b) :
    o=s ↔ a=b := by
  simp [test] at * <;> grind

theorem boundary (o s a : Nat) :
    ¬test «rava» o s a 0 ∧ test «rava» o s a a ↔ o=s ∧ a>0 := by
  simp [test] at * <;> grind

end Talmud.MatchedHandlingComparison
