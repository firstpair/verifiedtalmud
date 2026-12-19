import VerifiedTalmud.Catalog
/-! 29a:1. Yes. A man’s and a woman’s valuation. -/
namespace Talmud.ValuationManAndWoman
open Catalog

def words : List String := ["לחלק", "בין", "ערך", "איש", "לערך", "אשה"]

abbrev distinguish3816 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["לחלק"]) ∧
    (distinguish3816 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 5 = ["בין", "ערך", "איש", "לערך", "אשה"]) ∧
    (distinguish3816 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ValuationManAndWoman
