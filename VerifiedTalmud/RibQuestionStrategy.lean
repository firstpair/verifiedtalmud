import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 52a:15-18. The questioners hope to recover Rav’s answer to both cases by his reaction to the second.
MODEL: Assume monotonic disqualification and that an indignant reply to the two-case question identifies disqualification already in the single case. The latter is a proposed conversational cue.
-/
namespace Talmud.RibQuestionStrategy
open Catalog

def test (v : Person) (a b q : Prop) := v=«rav» ∧ ((a → b) ∧ (q ↔ b ∧ a))

theorem criterion (a b q : Prop) (h : test «rav» a b q) :
    (q ↔ a) ∧ (¬b → ¬q) := by
  simp [test] at * <;> grind

theorem boundary (b : Prop) :
    test «rav» True b True ∧ test «rav» False b False ↔ b := by
  simp [test] at * <;> grind

end Talmud.RibQuestionStrategy
