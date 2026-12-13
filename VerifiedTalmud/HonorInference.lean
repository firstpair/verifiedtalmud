import VerifiedTalmud.Catalog

namespace Talmud.HonorInference
open Catalog

/- SOURCE: Nazir 59a:5.
MODELING: Reconstruct Ammi’s inference in the particular incident, from an observed practice to fellowship and thence to release. Neither implication is generalized into a rule of evidence. -/

def honorInference (p : Person) (sign : Prop) (fellow : Prop) (release : Prop) := p=«rabbi-ammi» ∧ ((sign → fellow) ∧ (fellow → release))

theorem criterion (sign : Prop) (fellow : Prop) (release : Prop) (h : honorInference «rabbi-ammi» sign fellow release) (s : sign) : fellow ∧ release := by
  unfold honorInference at *
  grind

theorem consequence : honorInference «rabbi-ammi» True True True ∧ honorInference «rabbi-ammi» False True True := by
  unfold honorInference at *
  grind

end Talmud.HonorInference
