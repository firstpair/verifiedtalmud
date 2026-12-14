import VerifiedTalmud.Catalog

/-!
SOURCE: Keritot 16a:8-12. Rabbi Akiva successively tests Rabbi Eliezer’s analogy against present and eventual second obligations.
MODEL: Compare survival of the two objections alone. The second flag represents a possible future additional obligation.
-/
namespace Talmud.WarningMultiplicityRefinement
open Catalog

def test (v : Person) (p f : Prop) := v=«rabbi-eliezer-b-hyrcanus» ∧ ¬p ∨ v=«rabbi-akiva» ∧ ¬p ∧ ¬f

theorem criterion (p f : Prop) :
    test «rabbi-eliezer-b-hyrcanus» p f ∧ ¬test «rabbi-akiva» p f ↔ ¬p ∧ f := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-akiva»] at * <;> grind

theorem boundary (p f : Prop) :
    (test «rabbi-eliezer-b-hyrcanus» p f ↔ test «rabbi-akiva» p f) ↔ p ∨ ¬f := by
  simp [test,«rabbi-eliezer-b-hyrcanus»,«rabbi-akiva»] at * <;> grind

end Talmud.WarningMultiplicityRefinement
