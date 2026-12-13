import VerifiedTalmud.Catalog

namespace Talmud.MixingFitness
open Catalog

/- SOURCE: Nedarim 73a:3–4.
MODELING: Zeira’s suitability principle used as an analogy. Keep actual performance distinct from capacity. No general legal conclusion about a vow is inferred. -/

def passes (p : Person) (done : Prop) (possible : Prop) := p=«rav-zera» ∧ (done ∨ possible)

theorem criterion (done : Prop) (possible : Prop) : passes «rav-zera» done possible ∧ ¬done ↔ possible ∧ ¬done := by
  unfold passes at *
  grind

theorem consequence (done : Prop) (possible : Prop) (h : done → possible) : passes «rav-zera» done possible ↔ possible := by
  unfold passes at *
  grind

end Talmud.MixingFitness
