import VerifiedTalmud.Catalog

namespace Talmud.LostAndUnattained
open Catalog

/- SOURCE: Sotah 9b:1–2.
MODELING: Track the two setbacks in the serpent narrative by counting previously held advantages and newly sought ones. Assume all counted old benefits are withdrawn and none sought is gained. -/

def account (prior : Nat) (lost : Nat) (acquired : Nat) (finalCount : Nat) := lost=prior ∧ acquired=0 ∧ finalCount+lost=prior+acquired

theorem distinguishingDisappointmentFromLoss (prior : Nat) (lost : Nat) (acquired : Nat) (finalCount : Nat) : account prior lost acquired finalCount → 0<prior → finalCount<prior ∧ prior-finalCount=lost := by
  unfold account at *
  grind

theorem gapFromTheAim (prior : Nat) (desired : Nat) (lost : Nat) (acquired : Nat) (finalCount : Nat) : account prior lost acquired finalCount → (lost<prior+desired-finalCount ↔ 0<desired) := by
  unfold account at *
  grind

end Talmud.LostAndUnattained
