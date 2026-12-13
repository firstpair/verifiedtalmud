import VerifiedTalmud.Catalog

namespace Talmud.BenefitValue
open Catalog

/- SOURCE: Kiddushin 58a:16.
MODELING: Huna infers that discretion has value. The reply permits a separate proprietary basis in inherited produce. Assume those are the only two explanations under examination. -/

def benefitValue (p : Person) (valid : Prop) (valuable : Prop) (inherited : Prop) := p=«rav-huna» ∧ (valid → valuable ∨ inherited)

theorem criterion (valuable : Prop) : benefitValue «rav-huna» True valuable False ↔ valuable := by
  unfold benefitValue at *
  grind

theorem consequence (inherited : Prop) : benefitValue «rav-huna» True False inherited ↔ inherited := by
  unfold benefitValue at *
  grind

end Talmud.BenefitValue
