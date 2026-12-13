import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 24b:11-13. Abaye draws a lesson from Rabbi Yehoshua’s recovery of his ruling through a reminder of its rationale.
MODEL: Model possible recovery through unaided memory or a stated reason later supplied as a cue. This sufficient route abstracts the incident without guaranteeing recall in practice.
-/
namespace Talmud.ReasonRecallLesson
open Catalog

def test (v w : Person) (m s r : Prop) := v=«abaye» ∧ w=«rabbi-yehoshua-b-hananyah» ∧ (m ∨ (s ∧ r))

theorem criterion (m r : Prop) :
    test «abaye» «rabbi-yehoshua-b-hananyah» m True r ∧ ¬test «abaye» «rabbi-yehoshua-b-hananyah» m False r ↔ ¬m ∧ r := by
  simp [test,«abaye»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

theorem boundary (m s : Prop) :
    (test «abaye» «rabbi-yehoshua-b-hananyah» m s True ↔ test «abaye» «rabbi-yehoshua-b-hananyah» m s False) ↔ m ∨ ¬s := by
  simp [test,«abaye»,«rabbi-yehoshua-b-hananyah»] at * <;> grind

end Talmud.ReasonRecallLesson
