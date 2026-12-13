import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 69a:11. Rabbi Yose gives three months for small stock in place of thirty days.
MODEL: Represent actual lengths of the three months as parameters in days, not fixed conversions. Use completed days. Hold the same small-animal arrangement throughout.
-/
namespace Talmud.YoungAnimalTerm
open Catalog

def test (v : Person) (a b c d : Nat) := v=«rabbi-yose-b-chalafta» ∧ (a+b+c≤d)

theorem criterion (a b c d : Nat) (p : a+b+c>30) :
    (30≤d ∧ ¬test «rabbi-yose-b-chalafta» a b c d) ↔ 30≤d ∧ d-30<a+b+c-30 := by
  simp [test] at * <;> grind

theorem boundary (a b c d k : Nat) (q : d≤a+b+c) :
    test «rabbi-yose-b-chalafta» a b c (d+k) ↔ a+b+c-d≤k ∧ a+b+c-d+d=a+b+c := by
  simp [test] at * <;> grind

end Talmud.YoungAnimalTerm
