import VerifiedTalmud.Catalog

namespace Talmud.SilenceOnLeaving
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 3:1:16–17.
MODELING: Yose's silence addresses both those leaving and those staying. Compare the separate question about a withheld answer, testing two candidate motives without resolving either. -/

def silence (departure : Prop) (rebuke : Prop) := ((departure → ¬rebuke) ∧ (¬departure → ¬rebuke))

def possibilities (teaching : Prop) (pride : Prop) := teaching ∨ pride

theorem neitherActionRecoverable (departure : Prop) (rebuke : Prop) : silence departure rebuke → silence True rebuke ∧ silence False rebuke ∧ ¬rebuke := by
  unfold silence at *
  grind

theorem eliminationNeedsEvidence (departure : Prop) (rebuke : Prop) (teaching : Prop) (pride : Prop) : silence departure rebuke → (possibilities True False ∧ possibilities False True) ∧ (possibilities teaching pride → ¬teaching → pride) := by
  unfold silence possibilities at *
  grind

end Talmud.SilenceOnLeaving
