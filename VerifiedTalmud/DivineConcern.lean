import VerifiedTalmud.Catalog

namespace Talmud.DivineConcern
open Catalog

/- SOURCE: Jerusalem Talmud Sanhedrin 6:8:1.
MODELING: Meir argues from divine concern even for the wicked to concern for the righteous. Isolate the direction of that a fortiori inference without choosing the wording variant. -/

def divineConcern (p : Person) (lesser : Prop) (greater : Prop) (transfer : Prop) := p=«rabbi-meir» ∧ (transfer → lesser → greater)

theorem criterion (transfer : Prop) : divineConcern «rabbi-meir» True False transfer ↔ ¬transfer := by
  unfold divineConcern at *
  grind

theorem consequence : divineConcern «rabbi-meir» True True True ∧ divineConcern «rabbi-meir» False True True := by
  unfold divineConcern at *
  grind

end Talmud.DivineConcern
