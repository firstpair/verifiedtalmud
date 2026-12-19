import VerifiedTalmud.Catalog
/-! 13b:12. Nullified? No. -/
namespace Talmud.CutForEatingThenRoofing
open Catalog

def words : List String := ["אי", "קוצצן", "לאכילה", "מאי", "טעמייהו", "דרבנן", "וכי", "תימא", "קסברי", "רבנן", "כיון", "דנמלך", "עליהן", "לסיכוך", "בטלה", "ליה", "מחשבתו", "ומי", "בטלה", "ליה", "מחשבה", "בהכי", "והתנן", "כל", "הכלים"]

abbrev nullified5181 : Bool := false

theorem textualCase  :
    ((words.drop 10).take 7 = ["כיון", "דנמלך", "עליהן", "לסיכוך", "בטלה", "ליה", "מחשבתו"]) ∧
    (nullified5181 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 5 = ["ומי", "בטלה", "ליה", "מחשבה", "בהכי"]) ∧
    (nullified5181 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CutForEatingThenRoofing
