import VerifiedTalmud.Catalog

namespace Talmud.SeclusionThreshold
open Catalog

/- SOURCE: Jerusalem Talmud Sotah 1:2:1.
MODELING: Assume the stated warning and a positive duration threshold. Compare conversation alone with the combination of seclusion and elapsed time. -/

def restricted (elapsed : Nat) (threshold : Nat) (privateMeeting : Prop) := privateMeeting ∧ threshold≤elapsed

def speechOnly (privateMeeting : Prop) (conversation : Prop) := conversation ∧ ¬privateMeeting

theorem noTimeSubstitute (elapsed : Nat) (threshold : Nat) (privateMeeting : Prop) (conversation : Prop) : speechOnly privateMeeting conversation → threshold≤elapsed → ¬restricted elapsed threshold privateMeeting := by
  unfold restricted speechOnly at *
  grind

theorem leastExtension (elapsed : Nat) (threshold : Nat) (privateMeeting : Prop) : privateMeeting → elapsed<threshold → ∀ n, restricted (elapsed+n) threshold privateMeeting ↔ threshold-elapsed≤n := by
  unfold restricted at *
  grind

end Talmud.SeclusionThreshold
