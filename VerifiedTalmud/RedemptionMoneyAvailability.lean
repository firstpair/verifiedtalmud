import VerifiedTalmud.Catalog

namespace Talmud.RedemptionMoneyAvailability
open Catalog

/- SOURCE: Jerusalem Talmud Maaser Sheni 3:5:7.
MODELING: Model the question posed by Jonah about extending the proposed availability condition to a purchaser. Compare applying it with exempting the purchaser from this particular condition. No independent redemption entitlement is implied. -/

def test (p : Person) (remaining : Prop) (extension : Prop) (buyer : Prop) := p=«rabbi-yonah» ∧ (remaining ∨ (buyer ∧ ¬extension))

theorem purchaserDispute (remaining : Prop) (buyer : Prop) : ¬(test «rabbi-yonah» remaining True buyer ↔ test «rabbi-yonah» remaining False buyer) ↔ buyer ∧ ¬remaining := by
  unfold test at *
  grind

theorem whatFailureEstablishes (remaining : Prop) (extension : Prop) (buyer : Prop) : ¬test «rabbi-yonah» remaining extension buyer → ¬remaining ∧ (buyer → extension) := by
  unfold test at *
  grind

end Talmud.RedemptionMoneyAvailability
