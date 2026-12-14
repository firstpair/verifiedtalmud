import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Berakhot 8:3:4. Rabbi Shimon ben Elazar transmits Rabbi Meir’s grades for hands as one answer to a question about ordinary food.
MODEL: Compare two possible explanations of the relevance of hands for profane food. Either use this direct first-degree rule or invoke terumah treatment via special preparation. The flags select explanations rather than naming any anonymous adjudicator.
-/
namespace Talmud.ProfaneHandGrades
open Catalog

def test (v w : Person) (d s r : Prop) := v=«rabbi-shimon-b-elazar» ∧ w=«rabbi-meir» ∧ ((d ∨ (s ∧ r)))

theorem criterion (d s r : Prop) :
    test «rabbi-shimon-b-elazar» «rabbi-meir» d s r ∧ ¬test «rabbi-shimon-b-elazar» «rabbi-meir» d False r ↔ ¬d ∧ s ∧ r := by
  simp [test,«rabbi-shimon-b-elazar»,«rabbi-meir»] at * <;> grind

theorem boundary (d s r : Prop) :
    (test «rabbi-shimon-b-elazar» «rabbi-meir» False s r ∧ test «rabbi-shimon-b-elazar» «rabbi-meir» d s False) ↔ d ∧ s ∧ r := by
  simp [test,«rabbi-shimon-b-elazar»,«rabbi-meir»] at * <;> grind

end Talmud.ProfaneHandGrades
