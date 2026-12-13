import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 21b:17-20. The two accounts of Rav and Samuel’s dispute over the priestly exception shift the disputed stage.
MODEL: Compare only the formal allocation of answers under the two historical reports. Let a select the alternative report and s the second stage. The predicate records an affirmative response.
-/
namespace Talmud.TwoStagesReports
open Catalog

def test (v : Person) (a s : Prop) := (v=«rav» ∧ (¬a ∨ ¬s)) ∨ (v=«shmuel-(amora)» ∧ ¬a ∧ ¬s)

theorem criterion (a s : Prop) :
    test «rav» a s ∧ ¬test «shmuel-(amora)» a s ↔ ¬(a ↔ s) := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

theorem boundary (a s : Prop) :
    (test «rav» a s ↔ ¬test «shmuel-(amora)» (¬a) (¬s)) ∧ (test «shmuel-(amora)» a s ↔ ¬test «rav» (¬a) (¬s)) := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

end Talmud.TwoStagesReports
