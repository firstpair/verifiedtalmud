import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 26b:4-6. Two explanations of Avimi’s ordinance begin at opposite defaults and meet at permission to prepare only the form.
MODEL: Use stages zero, form alone, and complete writ. The baseline includes the proposed safeguard against preparing essential text.
-/
namespace Talmud.OpposingDefaults
open Catalog

def test (v : Person) (ordinance : Bool) := if ordinance then 1 else if v=«rabbi-meir» then 2 else 0

theorem midpoint :
    test «rabbi-meir» false-test «rabbi-meir» true=test «rabbi-elazar-b-shamua» true-test «rabbi-elazar-b-shamua» false ∧ test «rabbi-elazar-b-shamua» true=test «rabbi-meir» true := by
  simp [test,«rabbi-meir»,«rabbi-elazar-b-shamua»] at * <;> omega

theorem unique (n : Nat) :
    test «rabbi-meir» false+test «rabbi-elazar-b-shamua» false=2*n ↔ n=test «rabbi-meir» true := by
  simp [test,«rabbi-meir»,«rabbi-elazar-b-shamua»] at * <;> omega

end Talmud.OpposingDefaults
