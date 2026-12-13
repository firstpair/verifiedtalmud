import VerifiedTalmud.Catalog

namespace Talmud.CisternDirection
open Catalog

/- SOURCE: Jerusalem Talmud Avodah Zarah 4:8:4.
MODELING: Fix independent initial contact flags. Both means both portions eventually affected. Compare Huna’s first construction with Abba’s reverse direction, without collapsing the later reinterpretation. -/

def forward (p : Person) (pool : Prop) (both : Prop) := p=«rav-huna» ∧ (both ↔ pool)

def reverseRule (jet : Prop) (both : Prop) := both ↔ jet

theorem agreementCriterion (pool : Prop) (jet : Prop) (both : Prop) : (forward «rav-huna» pool both ↔ reverseRule jet both) ↔ (pool ↔ jet) := by
  unfold forward reverseRule at *
  grind

theorem directionalInference (pool : Prop) (jet : Prop) (both : Prop) : forward «rav-huna» pool both ∧ reverseRule jet both ∧ both ↔ pool ∧ jet ∧ both := by
  unfold forward reverseRule at *
  grind

end Talmud.CisternDirection
