import VerifiedTalmud.Catalog

namespace Talmud.TiberiasReversal
open Catalog

/- SOURCE: Eruvin 101b:13–14.
MODELING: Track only permission before and after the visit. The two accounts disagree about the direction of change, not its occurrence. -/

def restricts (a b : Person) (u v : Prop) := a=Person.eliezer ∧ b=«rabban-gamliel» ∧ u ∧ ¬v

def permits (a b : Person) (u v : Prop) := a=«rabbi-yose-b-chalafta» ∧ b=«rabban-gamliel» ∧ ¬u ∧ v

theorem sharedChange (prior : Prop) (finalState : Prop) : restricts Person.eliezer «rabban-gamliel» prior finalState ∨ permits «rabbi-yose-b-chalafta» «rabban-gamliel» prior finalState ↔ ¬(prior ↔ finalState) := by
  unfold restricts permits at *
  grind

theorem attributionFromOutcome (prior : Prop) (finalState : Prop) : ¬(prior ↔ finalState) → finalState → permits «rabbi-yose-b-chalafta» «rabban-gamliel» prior finalState ∧ ¬restricts Person.eliezer «rabban-gamliel» prior finalState := by
  unfold restricts permits at *
  grind

end Talmud.TiberiasReversal
