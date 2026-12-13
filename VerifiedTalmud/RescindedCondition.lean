import VerifiedTalmud.Catalog

namespace Talmud.RescindedCondition
open Catalog

/- SOURCE: Jerusalem Talmud Gittin 3:1:6.
MODELING: Yudan’s qualification of Rabbi’s view compared to the sages’ oral test for a written condition. Exclude the rival universal account. -/

def rabbiTest (p : Person) (rescinded : Prop) (oralBar : Prop) := p=rabi ∧ (rescinded ∨ oralBar)

def sages (oralBar : Prop) := oralBar

theorem narrowDispute (rescinded : Prop) (oralBar : Prop) : rabbiTest rabi rescinded oralBar ∧ ¬sages oralBar ↔ rescinded ∧ ¬oralBar := by
  unfold rabbiTest sages at *
  grind

theorem twoExamples (rescinded : Prop) : rescinded → rabbiTest rabi rescinded True ∧ rabbiTest rabi rescinded False ∧ sages True ∧ ¬sages False := by
  unfold rabbiTest sages at *
  grind

end Talmud.RescindedCondition
