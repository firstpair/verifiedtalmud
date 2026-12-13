import VerifiedTalmud.Catalog

namespace Talmud.LeakingAmphora
open Catalog

/- SOURCE: Jerusalem Talmud Beitzah 5:1:7.
MODELING: Use Zeira’s example to test the implication from saving to moving. Assume the uncommon arrangement is available and the receiver must stay when full. -/

def caseRule (p : Person) (save : Prop) (move : Prop) (full : Prop) := p=«rav-zera» ∧ save ∧ (full → ¬move)

theorem failedImplication (save : Prop) (move : Prop) (full : Prop) : caseRule «rav-zera» save move full → full → ¬(save → move) := by
  unfold caseRule at *
  grind

theorem compatibility (save : Prop) (move : Prop) (full : Prop) : caseRule «rav-zera» save move full ∧ (save → move) ↔ save ∧ move ∧ ¬full := by
  unfold caseRule at *
  grind

end Talmud.LeakingAmphora
