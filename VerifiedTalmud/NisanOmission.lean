import VerifiedTalmud.Catalog

namespace Talmud.NisanOmission
open Catalog

/- SOURCE: Taanit 28b:5.
MODELING: Reconstruct Rava’s inference from omission. Assume biblical Hallel with both additional offerings would force mention. -/

def inference (p : Person) (biblical : Prop) (extras : Prop) (listed : Prop) := p=rava ∧ (biblical ∧ extras → listed)

theorem negativeInference (biblical : Prop) (extras : Prop) (listed : Prop) : inference rava biblical extras listed → extras → ¬listed → ¬biblical := by
  unfold inference at *
  grind

theorem premiseSensitivity (extras : Prop) (listed : Prop) : ¬extras → ¬listed → inference rava True extras listed ∧ inference rava False extras listed := by
  unfold inference at *
  grind

end Talmud.NisanOmission
