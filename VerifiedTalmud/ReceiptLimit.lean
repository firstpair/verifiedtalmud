import VerifiedTalmud.Catalog

namespace Talmud.ReceiptLimit
open Catalog

/- SOURCE: Bava Batra 171b:4.
MODELING: Huna son of Yehoshua’s qualification, even for proponents of receipts. Positive partial repayment only. Independent procedures for full repayment excluded. -/

def receipt (p : Person) (debt : Nat) (paid : Nat) := p=«rav-huna-b-r-yehoshua» ∧ 0<paid ∧ paid<debt

theorem lastInstallment (debt : Nat) (paid : Nat) (extra : Nat) : receipt «rav-huna-b-r-yehoshua» debt paid → (¬receipt «rav-huna-b-r-yehoshua» debt (paid+extra) ↔ debt-paid≤extra) := by
  unfold receipt at *
  grind

theorem smallestEligibleDebt (debt : Nat) (paid : Nat) : (receipt «rav-huna-b-r-yehoshua» debt paid → 2≤debt) ∧ (2≤debt → receipt «rav-huna-b-r-yehoshua» debt 1) := by
  unfold receipt at *
  grind

end Talmud.ReceiptLimit
