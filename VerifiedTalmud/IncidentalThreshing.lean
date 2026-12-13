import VerifiedTalmud.Catalog

namespace Talmud.IncidentalThreshing
open Catalog

/- SOURCE: Bava Metzia 30a:6–8.
MODELING: Test the proposed reading of any labor against the two nursing cases. Intent denotes intent to thresh in addition. -/

def literal (work : Prop) := work

def purpose (work : Prop) (intent : Prop) := work ∧ intent

theorem bothExamples (work : Prop) : work → literal work ∧ purpose work True ∧ ¬purpose work False := by
  unfold literal purpose at *
  grind

theorem mixedPurposes (work : Prop) (intent : Prop) (nursing : Prop) : purpose work intent ∧ ¬(work ∧ intent ∧ ¬nursing) ↔ work ∧ intent ∧ nursing := by
  unfold purpose at *
  grind

end Talmud.IncidentalThreshing
