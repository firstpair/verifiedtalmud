import VerifiedTalmud.Catalog

namespace Talmud.ScholarlyFine
open Catalog

/- SOURCE: Jerusalem Talmud Kiddushin 3:11:2.
MODELING: Huna distinguishes inducement to give a writ from compulsion over the fine. Test whether a proposed enforcement program respects these two limits without answering the subsequent scholar question. -/

def complies (p : Person) (compelWrit : Prop) (compelFine : Prop) := p=«rav-huna» ∧ (¬compelWrit ∧ compelFine)

theorem criterion (compelWrit : Prop) (compelFine : Prop) : ¬complies «rav-huna» compelWrit compelWrit ∧ ¬complies «rav-huna» compelFine compelFine := by
  unfold complies at *
  grind

theorem consequence (compelWrit : Prop) (compelFine : Prop) : complies «rav-huna» False compelFine ∧ ¬complies «rav-huna» compelWrit compelFine ↔ compelWrit ∧ compelFine := by
  unfold complies at *
  grind

end Talmud.ScholarlyFine
