import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Taanit 4:5:22. Rabbi Hanina son of Rabbi Abbahu describes one absent fish kind on return from exile.
MODEL: Exclude the unnumbered birds. Count shibuta as one of the seven hundred fish kinds, with all eight hundred locust kinds returning. Test hypothetical additional missing kinds separately.
-/
namespace Talmud.ShibutaReturnCount
open Catalog

def test (v : Person) (f l x : Nat) := v=«rebbi-hananiah-b-rebbi-abbahu» ∧ (f+1+x=700 ∧ l=800)

theorem criterion (f l x : Nat) (h : test «rebbi-hananiah-b-rebbi-abbahu» f l x) :
    l-f=101+x ∧ 1500-(l+f)=x+1 := by
  simp [test] at * <;> grind

theorem boundary (f l x : Nat) (h : test «rebbi-hananiah-b-rebbi-abbahu» f l x) :
    f+l=1499 ↔ x=0 := by
  simp [test] at * <;> grind

end Talmud.ShibutaReturnCount
