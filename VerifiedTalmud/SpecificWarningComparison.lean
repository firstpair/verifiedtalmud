import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sanhedrin 5:1:7. Rabbi Yehuda ben Ilai’s precise notice principle is contrasted with notice only of relative severity.
MODEL: Model degree by an ordered integer scale. Compare an exact-match requirement to a hypothetical warning at least as high.
-/
namespace Talmud.SpecificWarningComparison
open Catalog

def test (v : Person) (a r : Nat) := v=«rabbi-yehudah-b-ilai» ∧ (a=r)

theorem criterion (a r : Nat) :
    a≤r ∧ ¬test «rabbi-yehudah-b-ilai» a r ↔ a<r := by
  simp [test] at * <;> grind

theorem boundary (a r x : Nat) (q : a≤r) :
    test «rabbi-yehudah-b-ilai» a (r-x) ∧ 0<a ↔ 0<a ∧ x=r-a := by
  simp [test] at * <;> grind

end Talmud.SpecificWarningComparison
