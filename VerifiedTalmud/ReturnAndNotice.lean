import VerifiedTalmud.Catalog

namespace Talmud.ReturnAndNotice
open Catalog

/- SOURCE: Jerusalem Talmud Bava Kamma 7:1:4.
MODELING: Test the closing solution against the problem of notice to both parties. Receipt ensures knowledge for the recipient. Witnessed means that the first taker is present for return to the owner. -/

def notice (ownerReceipt : Prop) (firstReceipt : Prop) (witnessed : Prop) (ownerKnows : Prop) (firstKnows : Prop) := (ownerReceipt → ownerKnows) ∧ (firstReceipt ∨ witnessed → firstKnows)

def solution (ownerReceipt : Prop) (witnessed : Prop) := ownerReceipt ∧ witnessed

theorem bothNotified (ownerReceipt : Prop) (firstReceipt : Prop) (witnessed : Prop) (ownerKnows : Prop) (firstKnows : Prop) : notice ownerReceipt firstReceipt witnessed ownerKnows firstKnows → solution ownerReceipt witnessed → ownerKnows ∧ firstKnows := by
  unfold notice solution at *
  grind

theorem unilateralReturns  : notice True False False True False ∧ notice False True False False True ∧ ¬notice True False True True False := by
  unfold notice at *
  grind

end Talmud.ReturnAndNotice
