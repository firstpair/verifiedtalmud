import VerifiedTalmud.Catalog

/-!
SOURCE: Sanhedrin 7b:4. Rav Huna assembles ten scholars while Rav Ashi calls all the local experts to share a decision.
MODEL: Illustrate the beam metaphor with equal fractions of one burden, including the convener. Compare shares via denominators. The text sets no quantitative responsibility rule.
-/
namespace Talmud.SharedBurdenComparison
open Catalog

def test (v : Person) (n d : Nat) := v=«rav-huna» ∧ d=11 ∨ v=«rav-ashi» ∧ d=n+1

theorem criterion (n x y : Nat) (h : test «rav-huna» n x) (q : test «rav-ashi» n y) :
    (x<y ↔ 10<n) ∧ (x=y ↔ n=10) := by
  simp [test,«rav-huna»,«rav-ashi»] at * <;> grind

theorem boundary (n x y : Nat) (h : test «rav-huna» n x) (q : test «rav-ashi» n y) :
    2*x≤y ↔ 21≤n := by
  simp [test,«rav-huna»,«rav-ashi»] at * <;> grind

end Talmud.SharedBurdenComparison
