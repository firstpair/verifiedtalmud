import VerifiedTalmud.Catalog
/-! 34b:12. Unresolved. Teiku. -/
namespace Talmud.ImpureFromTheFirstMark
open Catalog

def words : List String := ["אלא", "אי", "אמרת", "ויטהר", "תנן", "סוף", "סוף", "כי", "לא", "מטמיא", "לבתרייתא", "הא", "מיטמא", "וקאי", "מקמייתא", "מאי", "תיקו"]

abbrev resolved3411 : Bool := false

theorem textualCase  :
    ((words.drop 11).take 4 = ["הא", "מיטמא", "וקאי", "מקמייתא"]) ∧
    (resolved3411 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 2 = ["מאי", "תיקו"]) ∧
    (resolved3411 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ImpureFromTheFirstMark
