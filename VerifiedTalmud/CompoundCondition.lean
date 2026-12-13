import VerifiedTalmud.Catalog

namespace Talmud.CompoundCondition
open Catalog

/- SOURCE: Yevamot 53a:3–4.
MODELING: Ashi locates the dispute in whether conditions operate at all. Compare the alternative requiring a doubled formulation. Assume an otherwise effective ceremony. Hold the choice of formal test separate from whether the condition is fulfilled. -/

def blocked (p : Person) (operative fulfilled : Prop) := p=«rav-ashi» ∧ operative ∧ ¬fulfilled
def byForm (doubled fulfilled : Prop) := doubled ∧ ¬fulfilled

theorem gap (d f : Prop) : blocked «rav-ashi» True f ∧ ¬byForm d f ↔ ¬f ∧ ¬d := by
  unfold blocked byForm at *
  grind

theorem agreement (d f op : Prop) (h : ¬f) : (blocked «rav-ashi» op f ↔ byForm d f) ↔ (op ↔ d) := by
  unfold blocked byForm at *
  grind

end Talmud.CompoundCondition
