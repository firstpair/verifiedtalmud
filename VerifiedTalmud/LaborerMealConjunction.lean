import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 87a:17. Rav Hisda insists on bread and legumes as distinct components in the laborers’ meal.
MODEL: Assume a portion of each per worker under that reading. Count whole servings, without fixing their size or interpreting legume bread as two servings.
-/
namespace Talmud.LaborerMealConjunction
open Catalog

def test (v : Person) (b l n : Nat) := v=«rav-chisda» ∧ (n≤b ∧ n≤l)

theorem criterion (b l n k : Nat) (q : test «rav-chisda» b l n) :
    test «rav-chisda» b l (n+k) ↔ k≤b-n ∧ k≤l-n := by
  simp [test] at * <;> grind

theorem boundary (b l n : Nat) (q : test «rav-chisda» b l n) :
    b+l=2*n ↔ b=n ∧ l=n := by
  simp [test] at * <;> grind

end Talmud.LaborerMealConjunction
