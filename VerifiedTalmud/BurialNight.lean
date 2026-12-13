import VerifiedTalmud.Catalog

namespace Talmud.BurialNight
open Catalog

/- SOURCE: Zevachim 100b:13–14.
MODELING: Use the corrected distinction after Yosef’s objection. Restrict to the burial day and the immediately following night. -/

def whole (mourning : Prop) := mourning

def qualified (p : Person) (buried : Prop) (night : Prop) (mourning : Prop) := p=rabi ∧ (mourning ↔ ¬night ∨ ¬buried)

theorem disputeWindow (buried : Prop) (night : Prop) (mourning : Prop) : ¬(whole mourning ↔ qualified rabi buried night mourning) ↔ night ∧ buried := by
  unfold whole qualified at *
  grind

theorem residualEvidence (buried : Prop) (night : Prop) (mourning : Prop) : buried → qualified rabi buried night mourning → (mourning ↔ ¬night) := by
  unfold qualified at *
  grind

end Talmud.BurialNight
