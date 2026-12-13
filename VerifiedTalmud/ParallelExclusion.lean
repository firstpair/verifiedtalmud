import VerifiedTalmud.Catalog

/-!
SOURCE: Yevamot 70a:15-16. Rabbi Elazar argues by verbal analogy. Rabbi Akiva invokes the repeated expression directly.
MODEL: Compare availability of these reasons for the same exclusion. Do not infer a practical dispute.
-/
namespace Talmud.ParallelExclusion
open Catalog

def test (v : Person) (analogy repetition : Prop) := if v=«rabbi-elazar-b-shamua» then analogy else repetition

theorem gap (a r : Prop) :
    (test «rabbi-akiva» a r ∧ ¬test «rabbi-elazar-b-shamua» a r) ↔ ¬a ∧ r := by
  simp [test,«rabbi-elazar-b-shamua»,«rabbi-akiva»] at * <;> grind

theorem robust (a r : Prop) :
    ((test «rabbi-elazar-b-shamua» False r ∨ test «rabbi-akiva» False r) ∧ (test «rabbi-elazar-b-shamua» a False ∨ test «rabbi-akiva» a False)) ↔ a ∧ r := by
  simp [test,«rabbi-elazar-b-shamua»,«rabbi-akiva»] at * <;> grind

end Talmud.ParallelExclusion
