import VerifiedTalmud.Catalog

namespace Talmud.GuardPayment
open Catalog

/- SOURCE: Bava Kamma 110b:18.
MODELING: Abaye’s inference uses the nonreturn of money to heirs as evidence of partial atonement. The refund implication is a premise of the argument. -/

def guardPayment (p : Person) (paid : Prop) (partialCredit : Prop) (refund : Prop) := p=abaye ∧ ((paid ∧ ¬partialCredit → refund))

theorem criterion (paid : Prop) (partialCredit : Prop) (refund : Prop) (h : guardPayment abaye paid partialCredit refund) (p : paid) (q : ¬refund) : partialCredit := by
  unfold guardPayment at *
  grind

theorem consequence (paid : Prop) : guardPayment abaye paid False False ↔ ¬paid := by
  unfold guardPayment at *
  grind

end Talmud.GuardPayment
