import VerifiedTalmud.Catalog
/-! 66b:1. In this alternative reading assume a valid act of acquisition now. On default the effective date precedes the later deadline. The loan case still conditions title on nonpayment. Repayment leaves the lender without the field. -/
namespace Talmud.ConditionalTitleFromThePresent
open Catalog

def words : List String := ["איבעית", "אימא", "דאמר", "ליה", "קני", "מעכשיו"]

abbrev title116 (nowDate : Nat) (unpaid : Bool) := if unpaid then some nowDate else none

theorem textualCase (nowDate due : Nat) :
    ((words.drop 0).take 6 = ["איבעית", "אימא", "דאמר", "ליה", "קני", "מעכשיו"]) ∧
    (nowDate < due → ∃ d, title116 nowDate true = some d ∧ d < due) := by
  refine ⟨by decide, ?_⟩
  intro h; exact ⟨nowDate,rfl,h⟩

theorem consequence (u : Bool) :
    ((words.drop 4).take 2 = ["קני", "מעכשיו"]) ∧
    (title116 0 u = none ↔ u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.ConditionalTitleFromThePresent
