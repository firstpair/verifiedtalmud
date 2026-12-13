import VerifiedTalmud.Catalog

namespace Talmud.RoyalOmissionArgument
open Catalog

/- SOURCE: Sanhedrin 103b:13–14.
MODELING: Rava asks about Jehoiakim. The reply reports a reason about a commoner only. Model availability of a reported explanation rather than merit. No identification of the commoner with a prophet. -/

def reply (p : Person) (commonReason : Prop) (royalReason : Prop) := p=«jehoiakim» ∧ commonReason ∧ ¬royalReason

def bridge (commonReason : Prop) (royalReason : Prop) (transfer : Prop) := transfer → (commonReason → royalReason)

theorem analogicalLimit (commonReason : Prop) (royalReason : Prop) (transfer : Prop) : reply «jehoiakim» commonReason royalReason → (bridge commonReason royalReason transfer ↔ ¬transfer) := by
  unfold reply bridge at *
  grind

theorem missingEvidence (commonReason : Prop) (royalReason : Prop) (transfer : Prop) : bridge commonReason royalReason transfer → transfer → commonReason → royalReason ∧ ¬reply «jehoiakim» commonReason royalReason := by
  unfold reply bridge at *
  grind

end Talmud.RoyalOmissionArgument
