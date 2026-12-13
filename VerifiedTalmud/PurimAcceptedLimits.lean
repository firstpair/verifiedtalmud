import VerifiedTalmud.Catalog

namespace Talmud.PurimAcceptedLimits
open Catalog

/- SOURCE: Megillah 5b:9–10.
MODELING: In Rabba son of Rava's answer compare the accepted restrictions with the stronger inference from the initial festival wording. Ignore independent local customs. -/

def allowed (fast : Prop) (mourn : Prop) := ¬fast ∧ ¬mourn

def stronger (work : Prop) (fast : Prop) (mourn : Prop) := ¬fast ∧ ¬mourn ∧ ¬work

theorem practicalDifference (work : Prop) (fast : Prop) (mourn : Prop) : allowed fast mourn ∧ ¬stronger work fast mourn ↔ work ∧ ¬fast ∧ ¬mourn := by
  unfold allowed stronger at *
  grind

theorem independentBarriers (fast : Prop) (mourn : Prop) : ¬allowed fast mourn → ¬stronger False fast mourn := by
  unfold allowed stronger at *
  grind

end Talmud.PurimAcceptedLimits
