import VerifiedTalmud.Catalog

namespace Talmud.AirborneRestriction
open Catalog

/- SOURCE: Eruvin 88a:7–8.
MODELING: Isolate Rav’s rule as transmitted by Huna, with the only possible restriction on the upper balcony coming from the lower. Model distance as sufficient for use only through air. -/

def rule (source reporter : Person) (d a r : Prop) := source=rav ∧ reporter=«rav-huna» ∧ (d → a) ∧ (a → ¬r)

theorem distanceConsequence (distant : Prop) (airOnly : Prop) (restricted : Prop) : rule rav «rav-huna» distant airOnly restricted → distant → ¬restricted := by
  unfold rule at *
  grind

theorem countermodelToConverse  : (rule rav «rav-huna» False False True ∧ rule rav «rav-huna» False False False) ∧ ¬rule rav «rav-huna» True True True := by
  unfold rule at *
  grind

end Talmud.AirborneRestriction
