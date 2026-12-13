import VerifiedTalmud.Catalog

namespace Talmud.UncertainRepayment
open Catalog

/- SOURCE: Jerusalem Talmud Bava Kamma 10:7:1–2.
MODELING: Yohanan frames the known debt and doubtful repayment as clearing one’s obligation before Heaven. Contrast uncertainty about the original debt, avoiding the later variant of the exchange. -/

def uncertainRepayment (p : Person) (incurred : Prop) (certainReturn : Prop) (possibleReturn : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (incurred ∧ possibleReturn ∧ ¬certainReturn)

theorem criterion (incurred : Prop) : uncertainRepayment «rabbi-yochanan-b-napacha» incurred False True ↔ incurred := by
  unfold uncertainRepayment at *
  grind

theorem consequence (incurred : Prop) (possibleReturn : Prop) : uncertainRepayment «rabbi-yochanan-b-napacha» incurred False possibleReturn ∧ ¬uncertainRepayment «rabbi-yochanan-b-napacha» incurred True possibleReturn ↔ incurred ∧ possibleReturn := by
  unfold uncertainRepayment at *
  grind

end Talmud.UncertainRepayment
