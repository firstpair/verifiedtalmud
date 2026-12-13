import VerifiedTalmud.Catalog

namespace Talmud.WageDefense
open Catalog

/- SOURCE: Shevuot 45b:7.
MODELING: Rav’s account of the employer’s litigation option. Denial means an available defense of no hiring, payment the corresponding credibility for a paid-wages defense. -/

def optionRule (p : Person) (witnessed : Prop) (denial : Prop) (payment : Prop) := p=rav ∧ (¬witnessed → denial) ∧ (denial → payment)

theorem paymentInference (witnessed : Prop) (denial : Prop) (payment : Prop) : optionRule rav witnessed denial payment → ¬witnessed → payment := by
  unfold optionRule at *
  grind

theorem noConverse  : optionRule rav True False True ∧ optionRule rav False True True := by
  unfold optionRule at *
  grind

end Talmud.WageDefense
