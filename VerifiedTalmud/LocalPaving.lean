import VerifiedTalmud.Catalog

namespace Talmud.LocalPaving
open Catalog

/- SOURCE: Megillah 22b:12.
MODELING: Use a single representative among the others and isolate the local paving objection to bowing. -/

def ground (p : Person) (ravStone : Prop) (othersStone : Prop) (ravBound : Prop) (othersBound : Prop) := p=rav ∧ (ravBound ↔ ravStone) ∧ (othersBound ↔ othersStone)

theorem particularCase (ravStone : Prop) (othersStone : Prop) (ravBound : Prop) (othersBound : Prop) : ground rav ravStone othersStone ravBound othersBound → (ravBound ∧ ¬othersBound ↔ ravStone ∧ ¬othersStone) := by
  unfold ground at *
  grind

theorem mistakenGeneralization (ravStone : Prop) (othersStone : Prop) (ravBound : Prop) (othersBound : Prop) : ground rav ravStone othersStone ravBound othersBound → ((ravBound ↔ othersBound) ↔ (ravStone ↔ othersStone)) := by
  unfold ground at *
  grind

end Talmud.LocalPaving
