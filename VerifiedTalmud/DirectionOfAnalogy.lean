import VerifiedTalmud.Catalog

namespace Talmud.DirectionOfAnalogy
open Catalog

/- SOURCE: Pesachim 78a:16–17.
MODELING: Represent the two proposed inferences as implications between disagreement in the primary scriptural domain and disagreement in the second domain. Reverse records adopting the challenged converse. -/

def forward (primary : Prop) (secondary : Prop) := primary → secondary

def both (primary : Prop) (secondary : Prop) (reverse : Prop) := (primary → secondary) ∧ (reverse → (secondary → primary))

theorem problemWithReversing (primary : Prop) (secondary : Prop) : forward primary secondary → (¬both primary secondary True ↔ secondary ∧ ¬primary) := by
  unfold forward both at *
  grind

theorem equivalenceNeedsTwoDirections (primary : Prop) (secondary : Prop) : both primary secondary True ↔ (primary ↔ secondary) := by
  unfold both at *
  grind

end Talmud.DirectionOfAnalogy
