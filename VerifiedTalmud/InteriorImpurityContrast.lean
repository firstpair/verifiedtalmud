import VerifiedTalmud.Catalog

namespace Talmud.InteriorImpurityContrast
open Catalog

/- SOURCE: Niddah 42b:15–18.
MODELING: Test the proposed inference to interior impurity against the explicit exclusion in the reply. Exterior liability is the proposed stronger feature, not an assumption about every object. -/

def inference (exterior : Prop) (interior : Prop) := exterior → interior

def textRule (interior : Prop) (excluded : Prop) := excluded → ¬interior

theorem combinedRestriction (exterior : Prop) (interior : Prop) (excluded : Prop) : inference exterior interior → textRule interior excluded → ¬(exterior ∧ excluded) := by
  unfold inference textRule at *
  grind

theorem counterexampleCriterion (exterior : Prop) (interior : Prop) (excluded : Prop) : exterior → excluded → textRule interior excluded → ¬interior ∧ ¬inference exterior interior := by
  unfold inference textRule at *
  grind

end Talmud.InteriorImpurityContrast
