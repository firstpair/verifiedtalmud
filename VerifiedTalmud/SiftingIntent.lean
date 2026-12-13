import VerifiedTalmud.Catalog

namespace Talmud.SiftingIntent
open Catalog

/- SOURCE: Bava Metzia 26b:8.
MODELING: Model Rava’s alternative explanation for sifting after loss in sand. Treat hope of finding the original or another coin as candidate motives, without psychological certainty. -/

def plausible (p : Person) (sifts hope other : Prop) :=
 p=rava ∧ (sifts → hope ∨ other)

theorem compatible (a : Prop) : plausible rava True False a ↔ a := by
  unfold plausible at *
  grind

theorem unique (a : Prop) : (∀ h, plausible rava True h a → h) ↔ ¬a := by
  unfold plausible
  constructor
  · intro k; specialize k False; grind
  · grind

end Talmud.SiftingIntent
