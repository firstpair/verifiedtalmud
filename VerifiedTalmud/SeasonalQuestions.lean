import VerifiedTalmud.Catalog

namespace Talmud.SeasonalQuestions
open Catalog

/- SOURCE: Gittin 70b:19–20.
MODELING: Compare a seasonal expectation with a personal need in the proposed questioning procedure. Restrict explanations for the counterexample to confusion or personal preference. -/

def possible (unusual : Prop) (confused : Prop) (personal : Prop) := unusual → confused ∨ personal

def test (unusual : Prop) (confused : Prop) := unusual → confused

theorem falseInference (unusual : Prop) (confused : Prop) (personal : Prop) : possible unusual confused personal → ¬test unusual confused → personal := by
  unfold possible test at *
  grind

theorem whatMustBeRuledOut (unusual : Prop) (confused : Prop) (personal : Prop) : ¬personal → (possible unusual confused personal ↔ test unusual confused) := by
  unfold possible test at *
  grind

end Talmud.SeasonalQuestions
