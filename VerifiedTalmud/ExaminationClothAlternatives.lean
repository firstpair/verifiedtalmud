import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 17a:17. Shmuel gives linen or clean soft wool as alternatives for an examination cloth.
MODEL: Limit the comparison to the two materials. Model only the cited textual suitability condition, without offering medical guidance.
-/
namespace Talmud.ExaminationClothAlternatives
open Catalog

def test (v : Person) (l c s : Prop) := v=«shmuel-(amora)» ∧ (l ∨ c ∧ s)

theorem criterion (l c s : Prop) :
    test «shmuel-(amora)» l c s ∧ ¬test «shmuel-(amora)» l False s ↔ ¬l ∧ c ∧ s := by
  simp [test] at * <;> grind

theorem boundary (l c s : Prop) :
    (test «shmuel-(amora)» l c (¬s) ∧ test «shmuel-(amora)» l c s) ↔ l := by
  simp [test] at * <;> grind

end Talmud.ExaminationClothAlternatives
