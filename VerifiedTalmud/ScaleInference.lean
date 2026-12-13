import VerifiedTalmud.Catalog

namespace Talmud.ScaleInference
open Catalog

/- SOURCE: Chullin 66b:2–5.
MODELING: Analyze the apparent redundancy addressed by Abbahu. Assume the text’s implication from scales to fins. This is a logical premise of the discussion. -/

def scaleInference (p : Person) (scales : Prop) (fins : Prop) := p=«rabbi-abahu» ∧ ((scales → fins))

theorem criterion (scales : Prop) (fins : Prop) (h : scaleInference «rabbi-abahu» scales fins) : (scales ∧ fins) ↔ scales := by
  unfold scaleInference at *
  grind

theorem consequence (scales : Prop) (fins : Prop) : scaleInference «rabbi-abahu» scales fins ∧ ¬(fins → scales) ↔ fins ∧ ¬scales := by
  unfold scaleInference at *
  grind

end Talmud.ScaleInference
