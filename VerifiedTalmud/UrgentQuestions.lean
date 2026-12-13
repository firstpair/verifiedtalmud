import VerifiedTalmud.Catalog

namespace Talmud.UrgentQuestions
open Catalog

/- SOURCE: Yoma 73b:2.
MODELING: The two-question exception illustrated by David. Assume at most one counted response per question and track any unanswered questions separately. -/

def exception (p : Person) (questions : Nat) (answers : Nat) (unanswered : Nat) (urgent : Prop) := p=«king-david» ∧ urgent ∧ questions=2 ∧ answers=2 ∧ questions=answers+unanswered

theorem noRemainder (questions : Nat) (answers : Nat) (unanswered : Nat) (urgent : Prop) : exception «king-david» questions answers unanswered urgent → unanswered=0 := by
  unfold exception at *
  grind

theorem singleReplyIncompatible (questions : Nat) (answers : Nat) (unanswered : Nat) (urgent : Prop) : exception «king-david» questions answers unanswered urgent → ¬answers≤1 ∧ answers=questions := by
  unfold exception at *
  grind

end Talmud.UrgentQuestions
