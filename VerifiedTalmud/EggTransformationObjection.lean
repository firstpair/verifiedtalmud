import VerifiedTalmud.Catalog

namespace Talmud.EggTransformationObjection
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 3:5:7.
MODELING: Test the dilemma for a prohibited egg producing a chick, allowing just the three suggested grounds. Crushing rules out hatching and enclosure alone does not prohibit. -/

def account (crushed : Prop) (inside : Prop) (dragged : Prop) (hatches : Prop) (forbidden : Prop) := (crushed → ¬hatches) ∧ (forbidden → crushed ∨ dragged) ∧ (crushed ∨ inside ∨ dragged)

theorem survivingGround (crushed : Prop) (inside : Prop) (dragged : Prop) (hatches : Prop) (forbidden : Prop) : account crushed inside dragged hatches forbidden → hatches → forbidden → dragged ∧ ¬crushed := by
  unfold account at *
  grind

theorem logicalRepair (inside : Prop) : account False inside True True True ∧ ¬account False inside False True True := by
  unfold account at *
  grind

end Talmud.EggTransformationObjection
