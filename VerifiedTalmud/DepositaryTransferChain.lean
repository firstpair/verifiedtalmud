import VerifiedTalmud.Catalog

namespace Talmud.DepositaryTransferChain
open Catalog

/- SOURCE: Bava Kamma 107b:1–3.
MODELING: Each category indicates the partial-admission rule applies. Follow Rava's chain from unpaid to paid custody and then to borrowing. Treat the renter classification as disputed. -/

def chain (p : Person) (unpaid : Prop) (paid : Prop) (borrower : Prop) := p=rava ∧ unpaid ∧ (unpaid → paid) ∧ (paid → borrower)

def classification (unpaid : Prop) (paid : Prop) (renter : Prop) (paidModel : Prop) := (paidModel → (renter ↔ paid)) ∧ (¬paidModel → (renter ↔ unpaid))

theorem renterInvariant (unpaid : Prop) (paid : Prop) (borrower : Prop) (renter : Prop) (paidModel : Prop) : chain rava unpaid paid borrower → classification unpaid paid renter paidModel → paid ∧ borrower ∧ renter := by
  unfold chain classification at *
  grind

theorem noInferenceOfStatus (unpaid : Prop) (paid : Prop) (borrower : Prop) (renter : Prop) : chain rava unpaid paid borrower → renter → classification unpaid paid renter True ∧ classification unpaid paid renter False := by
  unfold chain classification at *
  grind

end Talmud.DepositaryTransferChain
