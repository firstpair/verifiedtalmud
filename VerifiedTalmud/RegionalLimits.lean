import VerifiedTalmud.Catalog

namespace Talmud.RegionalLimits
open Catalog

/- SOURCE: Chullin 136a:17.
MODELING: Ilai’s paired geographical restrictions on gifts and first fleece are necessary conditions only. No choice between homonymous catalogue entries. -/

def limits (domestic : Prop) (gifts : Prop) (fleece : Prop) := (gifts → domestic) ∧ (fleece → domestic)

theorem jointExclusion (domestic : Prop) (gifts : Prop) (fleece : Prop) : ¬domestic → (limits domestic gifts fleece ↔ ¬gifts ∧ ¬fleece) := by
  unfold limits at *
  grind

theorem noMutualDependence (domestic : Prop) (gifts : Prop) (fleece : Prop) : limits True True False ∧ limits True False True ∧ (¬(gifts ↔ fleece) → limits domestic gifts fleece → domestic) := by
  unfold limits at *
  grind

end Talmud.RegionalLimits
