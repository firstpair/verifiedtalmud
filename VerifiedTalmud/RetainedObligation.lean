import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Peah 3:5:4. Two explanations for Judah’s retained-field rule. The passage tests a buyer’s unauthorized separation and destruction of the seller’s share.
MODEL: Count money recoverable under the reserved-obligation reading across two independent transactions.
-/
namespace Talmud.RetainedObligation
open Catalog

def reimbursement (v : Person) (reserved : Bool) (a b : Nat) :=
  if v=«rabbi-yehudah-b-ilai» ∧ reserved then a+b else 0

theorem detect (a b : Nat) :
    reimbursement «rabbi-yehudah-b-ilai» true a b ≠ reimbursement «rabbi-yehudah-b-ilai» false a b ↔
    a>0 ∨ b>0 := by
  simp [reimbursement]; omega

theorem offset (a b c d : Nat) :
    reimbursement «rabbi-yehudah-b-ilai» true a b =
      reimbursement «rabbi-yehudah-b-ilai» true c d ↔
    (a≤c ∧ d≤b ∧ c-a=b-d) ∨ (c≤a ∧ b≤d ∧ a-c=d-b) := by
  simp [reimbursement]; omega

end Talmud.RetainedObligation
