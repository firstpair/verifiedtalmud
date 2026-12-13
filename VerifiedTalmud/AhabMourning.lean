import VerifiedTalmud.Catalog

namespace Talmud.AhabMourning
open Catalog

/- SOURCE: Moed Katan 28b:19.
MODELING: Isolate the comparative premise of the argument from Ahab to the sons. The praise itself is not a measured quantity. -/

def inference (p : Person) (mourned : Prop) (sonsMourned : Prop) (greaterMerit : Prop) := p=«ahab» ∧ (mourned ∧ greaterMerit → sonsMourned)

theorem requiredQualification (mourned : Prop) (sonsMourned : Prop) (greaterMerit : Prop) : inference «ahab» mourned sonsMourned greaterMerit → mourned → ¬sonsMourned → ¬greaterMerit := by
  unfold inference at *
  grind

theorem dependenceOnComparison (mourned : Prop) (sonsMourned : Prop) (greaterMerit : Prop) : mourned → greaterMerit → (inference «ahab» mourned sonsMourned greaterMerit ↔ sonsMourned) := by
  unfold inference at *
  grind

end Talmud.AhabMourning
