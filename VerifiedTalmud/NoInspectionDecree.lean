import VerifiedTalmud.Catalog
/-! 36a:10–11. Not decreed. Own views. -/
namespace Talmud.NoInspectionDecree
open Catalog

def paragraph10 : List String := ["ותטמא", "מפקידה", "לפקידה", "כיון", "דמעת", "לעת", "ליכא", "מפקידה", "לפקידה", "נמי", "לא", "גזרו", "בה", "רבנן"]
def paragraph11 : List String := ["תא", "שמע", "יולדת", "בזוב", "שספרה", "ולא", "טבלה", "וראתה", "הלכו", "ב\"ש", "לשיטתן", "ובית", "הלל", "לשיטתן"]

def words : List String := paragraph10 ++ paragraph11
abbrev decreed5562 : Bool := false

theorem textualCase  :
    ((words.drop 7).take 7 = ["מפקידה", "לפקידה", "נמי", "לא", "גזרו", "בה", "רבנן"]) ∧
    (decreed5562 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 22).take 6 = ["הלכו", "ב\"ש", "לשיטתן", "ובית", "הלל", "לשיטתן"]) ∧
    (decreed5562 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoInspectionDecree
