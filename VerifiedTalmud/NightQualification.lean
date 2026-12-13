import VerifiedTalmud.Catalog

namespace Talmud.NightQualification
open Catalog

/- SOURCE: Jerusalem Talmud Yoma 6:6:9.
MODELING: Test the closing a fortiori argument about time and actor eligibility. The transfer from a stricter actor rule to a looser one is an explicit premise, not an assumed general law. -/

def comparison (sourceNight : Prop) (sourceLay : Prop) (targetLay : Prop) := sourceNight ∧ ¬sourceLay ∧ targetLay

def transfer (sourceNight : Prop) (sourceLay : Prop) (targetNight : Prop) (targetLay : Prop) := sourceNight ∧ (sourceLay → targetLay) → targetNight

theorem inheritedQualification (sourceNight : Prop) (sourceLay : Prop) (targetNight : Prop) (targetLay : Prop) : comparison sourceNight sourceLay targetLay → (¬targetNight ↔ ¬transfer sourceNight sourceLay targetNight targetLay) := by
  unfold comparison transfer at *
  grind

theorem insufficientActorFacts (sourceNight : Prop) (sourceLay : Prop) (targetLay : Prop) : comparison sourceNight sourceLay targetLay → ¬transfer sourceNight sourceLay False targetLay ∧ transfer sourceNight sourceLay True targetLay := by
  unfold comparison transfer at *
  grind

end Talmud.NightQualification
