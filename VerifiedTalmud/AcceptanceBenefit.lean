import VerifiedTalmud.Catalog

namespace Talmud.AcceptanceBenefit
open Catalog

/- SOURCE: Kiddushin 7a:6–7.
MODELING: Mar Zutra’s defense of Rav Pappa relies on the benefit of a distinguished recipient accepting the gift. Contrast acquisition through an accompanying asset. Only test the proposed rationale. -/

def benefit (reporter source : Person) (esteemed accepts accompanying : Prop) := reporter=«mar-zutra» ∧ source=«rav-pappa» ∧ esteemed ∧ accepts ∧ ¬accompanying

theorem decisive (e a : Prop) : benefit «mar-zutra» «rav-pappa» e True a ∧ ¬benefit «mar-zutra» «rav-pappa» e False a ↔ e ∧ ¬a := by
  unfold benefit at *
  grind

theorem disjoint (a : Prop) : ¬∃ e, benefit «mar-zutra» «rav-pappa» e a True := by
  unfold benefit at *
  grind

end Talmud.AcceptanceBenefit
