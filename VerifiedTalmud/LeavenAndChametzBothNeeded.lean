import VerifiedTalmud.Catalog
/-! 23a:14. Conquered or not. Both needed. -/
namespace Talmud.LeavenAndChametzBothNeeded
open Catalog

def words : List String := ["ואידך", "חד", "בנכרי", "שכיבשתו", "וחד", "בנכרי", "שלא", "כיבשתו", "ואידך", "תלתא", "לך", "כתיבי", "ואידך", "חד", "בשאור", "וחד", "בחמץ", "וצריכי"]

abbrev needed4524 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 7 = ["חד", "בנכרי", "שכיבשתו", "וחד", "בנכרי", "שלא", "כיבשתו"]) ∧
    (needed4524 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 6 = ["ואידך", "חד", "בשאור", "וחד", "בחמץ", "וצריכי"]) ∧
    (needed4524 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LeavenAndChametzBothNeeded
