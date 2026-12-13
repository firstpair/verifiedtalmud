import VerifiedTalmud.Catalog

namespace Talmud.InitialAndLaterRejection
open Catalog

/- SOURCE: Sukkah 33b:6–8.
MODELING: Model recovery after picking under two disqualification histories. Same-day darkening uses the later case. -/

def test (dark : Nat) (start : Nat) (recovered : Prop) (initialRule : Prop) (laterRule : Prop) := recovered ↔ ((dark<start ∧ initialRule) ∨ (start≤dark ∧ laterRule))

theorem whichConclusionFollows (dark : Nat) (start : Nat) (recovered : Prop) (initialRule : Prop) (laterRule : Prop) : test dark start recovered initialRule laterRule → recovered → ¬laterRule → dark<start ∧ initialRule := by
  unfold test at *
  grind

theorem openIssue (dark : Nat) (start : Nat) : dark<start → test dark start True True True ∧ test dark start True True False := by
  unfold test at *
  grind

end Talmud.InitialAndLaterRejection
