import VerifiedTalmud.Catalog

namespace Talmud.ThreeCupFeatures
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 7:5:7.
MODELING: Analyze Aha's three enumerated conditions as a conjunction. The later blessing is not treated as part of the test. -/

def cup (full : Prop) (decorated : Prop) (washed : Prop) (qualified : Prop) := qualified ↔ full ∧ decorated ∧ washed

theorem identifyingAMissingFeature (full : Prop) (decorated : Prop) (washed : Prop) (qualified : Prop) : cup full decorated washed qualified → full → decorated → ¬qualified → ¬washed := by
  unfold cup at *
  grind

theorem singleRepairCriterion (full : Prop) (decorated : Prop) (washed : Prop) (qualified : Prop) : cup full decorated washed qualified → ¬qualified → (cup full decorated True True ↔ full ∧ decorated ∧ ¬washed) := by
  unfold cup at *
  grind

end Talmud.ThreeCupFeatures
