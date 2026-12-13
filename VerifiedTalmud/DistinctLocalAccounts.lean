import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 14:3:7. Rav and Shmuel are associated with different ninety-nine-to-one descriptions. The passage invokes local conditions.
MODEL: Test compatibility on a hypothetical common hundred with overlapping attributions. Neither frequencies nor causes are empirical claims.
-/
namespace Talmud.DistinctLocalAccounts
open Catalog

def test (v : Person) (own shared : Nat) := (v=«rav» ∨ v=«shmuel-(amora)») ∧ own+shared=99

theorem criterion (a b s : Nat) (h : test «rav» a s) (k : test «shmuel-(amora)» b s) (q : a+b+s≤100) :
    98≤s ∧ a=b := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

theorem boundary (a b s : Nat) (h : test «rav» a s) (k : test «shmuel-(amora)» b s) (q : a+b+s<100) :
    a=0 ∧ b=0 ∧ s=99 := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

end Talmud.DistinctLocalAccounts
