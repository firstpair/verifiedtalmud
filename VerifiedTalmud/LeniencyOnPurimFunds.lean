import VerifiedTalmud.Catalog
/-! 107a:1. The word completes Rabban Shimon ben Gamliel’s ruling on 106b. Model the sandal strap example where donors do not insist on the specified use. Compare the preceding rule requiring a stipulation with the lenient position on this purchase. -/
namespace Talmud.LeniencyOnPurimFunds
open Catalog

def words : List String := ["מיקל"]

abbrev permit521 (lenient stipulated : Bool) := lenient || stipulated

theorem textualCase (s : Bool) :
    ((words.drop 0).take 1 = ["מיקל"]) ∧
    (permit521 true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    ((words.drop 0).take 1 = ["מיקל"]) ∧
    (permit521 true s ≠ permit521 false s ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.LeniencyOnPurimFunds
