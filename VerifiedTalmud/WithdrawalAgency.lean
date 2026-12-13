import VerifiedTalmud.CaravanWithdrawal
import VerifiedTalmud.Catalog

namespace Talmud.WithdrawalAgency
open Catalog
set_option autoImplicit false

def acting (p : Person) (r t : Nat) := p=«rav-nachman-b-yaakov» ∧ t<r

theorem before (r t k : Nat) (x : acting «rav-nachman-b-yaakov» r t) : acting «rav-nachman-b-yaakov» r (t+k) ↔ k<r-t := by
  unfold acting at *
  grind

theorem caravan (r t : Nat) (h : r≠t) : ¬acting «rav-nachman-b-yaakov» r t ↔ CaravanWithdrawal.own «rava» r t True := by
  unfold acting CaravanWithdrawal.own
  grind

end Talmud.WithdrawalAgency
