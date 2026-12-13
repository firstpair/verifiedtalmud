import VerifiedTalmud.Catalog

namespace Talmud.StoneLayers
open Catalog

/- SOURCE: Jerusalem Talmud Sheviit 2:2:6.
MODELING: Use Jonah’s partition with the English allocation of loose stones to the layer rule and attached stones to the date rule. -/

def eligible (p : Person) (attached : Prop) (upper : Prop) (beforeYear : Prop) := p=«rabbi-yonah» ∧ ((attached ∧ beforeYear) ∨ (¬attached ∧ upper))

theorem dateDependence (attached : Prop) (upper : Prop) : eligible «rabbi-yonah» attached upper True ∧ ¬eligible «rabbi-yonah» attached upper False ↔ attached := by
  unfold eligible at *
  grind

theorem layerError (attached : Prop) (upper : Prop) (beforeYear : Prop) : upper ∧ ¬eligible «rabbi-yonah» attached upper beforeYear ↔ upper ∧ attached ∧ ¬beforeYear := by
  unfold eligible at *
  grind

end Talmud.StoneLayers
