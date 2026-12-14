import VerifiedTalmud.Catalog

namespace Talmud.PerfumeAndTeaching
open Catalog

/- SOURCE: Avodah Zarah 35b:7–8.
MODELING: Use the perfume analogy as an equivalence between exposure and diffusion. Model the further reward of learning hidden matters only in the forward direction. -/

def lesson (p : Person) (revealed : Prop) (diffused : Prop) (learned : Prop) := p=«rav-nahman-b-hisda» ∧ (revealed ↔ diffused) ∧ (revealed → learned)

theorem furtherBenefit (revealed : Prop) (diffused : Prop) (learned : Prop) : lesson «rav-nahman-b-hisda» revealed diffused learned → diffused → learned := by
  unfold lesson at *
  grind

theorem limitOfReversal (revealed : Prop) (diffused : Prop) (learned : Prop) : lesson «rav-nahman-b-hisda» False False True ∧ (lesson «rav-nahman-b-hisda» revealed diffused learned → ¬learned → ¬diffused ∧ ¬revealed) := by
  unfold lesson at *
  grind

end Talmud.PerfumeAndTeaching
