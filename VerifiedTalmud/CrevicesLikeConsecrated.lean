import VerifiedTalmud.Catalog
/-! 61a:8. The flag says whether the field is compared to consecrated property. Consecrated property. -/
namespace Talmud.CrevicesLikeConsecrated
open Catalog

def words : List String := ["הכא", "מאי", "להקדש", "מדמינן", "לה", "או", "למכר", "מדמינן", "לה", "מסתברא", "להקדש", "מדמינן", "לה", "דאמר", "לה", "אנא", "טרחנא", "וזרענא", "ומייתינא"]

abbrev counted2921 (consecrated : Bool) : Bool := consecrated

theorem textualCase  :
    ((words.drop 0).take 9 = ["הכא", "מאי", "להקדש", "מדמינן", "לה", "או", "למכר", "מדמינן", "לה"]) ∧
    (counted2921 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 4 = ["מסתברא", "להקדש", "מדמינן", "לה"]) ∧
    (counted2921 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CrevicesLikeConsecrated
