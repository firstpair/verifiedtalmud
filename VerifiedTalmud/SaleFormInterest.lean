import VerifiedTalmud.Catalog
/-! 62b:1. Not reclaimed from lender. Treated as a sale. -/
namespace Talmud.SaleFormInterest
open Catalog

def words : List String := ["ובדינינו", "אין", "מחזירין", "ממלוה", "ללוה", "אמר", "ליה", "אינהו", "בתורת", "זביני", "אתא", "לידייהו"]

abbrev returned4434 (viewedAsSale : Bool) : Bool := !viewedAsSale

theorem textualCase  :
    ((words.drop 0).take 5 = ["ובדינינו", "אין", "מחזירין", "ממלוה", "ללוה"]) ∧
    (returned4434 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 5 = ["אינהו", "בתורת", "זביני", "אתא", "לידייהו"]) ∧
    (returned4434 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SaleFormInterest
