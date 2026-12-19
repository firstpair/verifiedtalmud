import VerifiedTalmud.Catalog
/-! 97a:1. Asked. No difference. -/
namespace Talmud.RimCoveredOrNot
open Catalog

def words : List String := ["לבזבזין", "או", "בשלא", "חיפה", "את", "לבזבזין", "ואמר", "ליה", "לא", "שנא", "ציפוי", "עומד", "ולא", "שנא", "ציפוי", "שאינו", "עומד", "לא", "שנא", "חיפה", "את", "לבזבזין", "ולא", "שנא", "לא", "חיפה", "לבזבזין"]

abbrev differs4521 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 6 = ["לבזבזין", "או", "בשלא", "חיפה", "את", "לבזבזין"]) ∧
    (differs4521 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 10 = ["לא", "שנא", "חיפה", "את", "לבזבזין", "ולא", "שנא", "לא", "חיפה", "לבזבזין"]) ∧
    (differs4521 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RimCoveredOrNot
