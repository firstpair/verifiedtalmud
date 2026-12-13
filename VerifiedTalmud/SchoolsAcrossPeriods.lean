import VerifiedTalmud.Catalog

namespace Talmud.SchoolsAcrossPeriods
open Catalog

/- SOURCE: Chullin 44a:1–3.
MODELING: Take following a school to mean applying its leniencies and stringencies consistently. Compare the choice before the heavenly voice with the proposed restriction afterward. Keep schools distinct from founders. -/

def choice (followsH : Prop) (followsS : Prop) := ¬(followsH ↔ followsS)

def timed (later : Prop) (followsH : Prop) (followsS : Prop) := ¬(followsH ↔ followsS) ∧ (later → followsH)

theorem excludedOption (later : Prop) (followsH : Prop) (followsS : Prop) : choice followsH followsS ∧ ¬timed later followsH followsS ↔ later ∧ followsS ∧ ¬followsH := by
  unfold choice timed at *
  grind

theorem stablePractice (followsH : Prop) (followsS : Prop) : timed True followsH followsS ∧ timed False followsH followsS ↔ followsH ∧ ¬followsS := by
  unfold timed at *
  grind

end Talmud.SchoolsAcrossPeriods
