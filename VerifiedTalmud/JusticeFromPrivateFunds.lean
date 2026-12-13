import VerifiedTalmud.Catalog

namespace Talmud.JusticeFromPrivateFunds
open Catalog

/- SOURCE: Sanhedrin 6b:7–9.
MODELING: Test the alternative account of David's justice and charity by tracking one poor debtor's award. Treat payment from private funds as replacing rather than adding to the debtor's contribution. -/

def account (p : Person) (debt : Nat) (privatePayment : Nat) (debtorPayment : Nat) (received : Nat) := p=«king-david» ∧ privatePayment=debt ∧ received=privatePayment+debtorPayment ∧ received=debt

theorem fullAwardWithoutCollection (debt : Nat) (privatePayment : Nat) (debtorPayment : Nat) (received : Nat) : account «king-david» debt privatePayment debtorPayment received → debtorPayment=0 ∧ received=privatePayment := by
  unfold account at *
  grind

theorem reliefUnderAShortfall (debt : Nat) (g d r lesser own : Nat) : account «king-david» debt g d r → lesser<g → lesser+own=r → d<own ∧ own=g-lesser := by
  unfold account at *
  grind

end Talmud.JusticeFromPrivateFunds
