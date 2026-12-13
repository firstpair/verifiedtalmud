import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 62b:3. Abaye and Rava offer distinct answers to a challenge based on qualified names.
MODEL: Test only whether the modifier objection survives each answer, with pre-Sinai usage, textual specificity, and local use of a modifier. Other causes of disqualification are excluded.
-/
namespace Talmud.ModifiedBirdNames
open Catalog

def test (v : Person) (p t l : Prop) := v=«abaye» ∧ p ∧ t ∨ v=«rava» ∧ l

theorem criterion (p t l : Prop) :
    ¬test «abaye» p t l ∧ ¬test «rava» p t l ↔ (¬p ∨ ¬t) ∧ ¬l := by
  simp [test,«abaye»,«rava»] at * <;> grind

theorem boundary (p t l : Prop) :
    ((test «abaye» p t l ↔ test «rava» p t l) ↔ (l ↔ p ∧ t)) := by
  simp [test,«abaye»,«rava»] at * <;> grind

end Talmud.ModifiedBirdNames
