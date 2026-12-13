import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 97a:7. Rav Naḥman distinguishes ordinary unauthorized occupancy from a creditor lodging with the debtor.
MODEL: Compare an agreed positive rental valuation for each credited period, excluding unrelated rent obligations.
-/
namespace Talmud.LoanAndRent
open Catalog

def test (v : Person) (creditor : Bool) (rent : Nat) := if v=«rav-nachman-b-yaakov» ∧ creditor then rent else 0

theorem gap (r : Nat) :
    test «rav-nachman-b-yaakov» true r>test «rav-nachman-b-yaakov» false r ↔ 0<r := by
  simp [test] at * <;> omega

theorem aggregate (a b : Nat) :
    test «rav-nachman-b-yaakov» true (a+b)-test «rav-nachman-b-yaakov» true a=test «rav-nachman-b-yaakov» true b := by
  simp [test] at * <;> omega

end Talmud.LoanAndRent
