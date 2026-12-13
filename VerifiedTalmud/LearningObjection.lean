import VerifiedTalmud.Catalog

/-!
SOURCE: Shabbat 103a:3. Rabbah’s training explanation encounters the example of learning by observation. Abaye and Rava give a workshop precedent.
MODEL: Compare the training-only inference tested by the objection with actual performance in the craft. Do not attribute the extrapolation to Rabbah.
-/
namespace Talmud.LearningObjection
open Catalog

def test (v : Person) (l a : Prop) := v=«rabbah-b-nachmani» ∧ l ∨ (v=«abaye» ∨ v=«rava») ∧ a

theorem criterion (l a : Prop) :
    test «rabbah-b-nachmani» l a ∧ ¬test «abaye» l a ∧ ¬test «rava» l a ↔ l ∧ ¬a := by
  simp [test,«rabbah-b-nachmani»,«abaye»,«rava»] at * <;> grind

theorem boundary (l a : Prop) :
    (test «rabbah-b-nachmani» l a ↔ test «abaye» l a) ∧ (test «rabbah-b-nachmani» l a ↔ test «rava» l a) ↔ (a ↔ l) := by
  simp [test,«rabbah-b-nachmani»,«abaye»,«rava»] at * <;> grind

end Talmud.LearningObjection
