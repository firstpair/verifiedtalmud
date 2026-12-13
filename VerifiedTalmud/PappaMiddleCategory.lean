import VerifiedTalmud.Catalog

/-!
SOURCE: Makkot 8a:8-9. Pappa distinguishes occasional daytime presence from routine presence and complete absence.
MODEL: Study the legal distinction between two extremes in terms of actual use frequency. Assume a nonempty sample and model routine as every observation for illustration only.
-/
namespace Talmud.PappaMiddleCategory
open Catalog

def test (v : Person) (visits opportunities : Nat) := v=«rav-pappa» ∧ visits≠0 ∧ visits<opportunities

theorem criterion (v n : Nat) (_h : test «rav-pappa» v n) :
    2≤n ∧ test «rav-pappa» (n-v) n := by
  simp [test] at * <;> grind

theorem boundary (v n : Nat) (_h : v≤n) :
    test «rav-pappa» (v+1) (n+1) ∧ ¬test «rav-pappa» v n ↔ v=0 ∧ 0<n := by
  simp [test] at * <;> grind

end Talmud.PappaMiddleCategory
