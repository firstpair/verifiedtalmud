import VerifiedTalmud.Catalog

namespace Talmud.JoyAndGriefOnOneDay
open Catalog

/- SOURCE: Moed Katan 25b:9.
MODELING: The eulogy juxtaposes joy and mourning on the same day. Assume a time window of whole days, and test the stronger claim that successive events must occur on distinct days. -/

def account (birth : Nat) (death : Nat) := birth=death

def window (birth : Nat) (early : Nat) (late : Nat) := early≤birth ∧ birth<late

theorem sameObservationWindow (birth : Nat) (death : Nat) (early : Nat) (late : Nat) : account birth death → (window birth early late ↔ early≤death ∧ death<late) := by
  unfold account window at *
  grind

theorem earliestSeparationFails (birth : Nat) (death : Nat) : account birth death → window birth birth (birth+1) ∧ window death birth (birth+1) ∧ ¬(birth+1≤death) := by
  unfold account window at *
  grind

end Talmud.JoyAndGriefOnOneDay
