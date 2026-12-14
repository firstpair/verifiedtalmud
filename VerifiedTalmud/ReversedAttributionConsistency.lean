import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 46b:7-11. Shmuel reverses both attributions while Abaye preserves them and distinguishes the cases.
MODEL: Compare whether Rabbi Yehuda is still assigned concern in the opening and closing of the current case. Do not infer a uniform rule on vows.
-/
namespace Talmud.ReversedAttributionConsistency
open Catalog

def test (v : Person) (o c : Prop) := v=«shmuel-(amora)» ∧ ¬o ∧ ¬c ∨ v=«abaye» ∧ o ∧ c

theorem criterion (o c : Prop) :
    ¬test «shmuel-(amora)» o c ∧ ¬test «abaye» o c ↔ ¬(o ↔ c) := by
  simp [test,«shmuel-(amora)»,«abaye»] at * <;> grind

theorem boundary (o c : Prop) (q : test «shmuel-(amora)» o c ∨ test «abaye» o c) :
    (test «abaye» o c ↔ c) ∧ (test «shmuel-(amora)» o c ↔ ¬o) := by
  simp [test,«shmuel-(amora)»,«abaye»] at * <;> grind

end Talmud.ReversedAttributionConsistency
