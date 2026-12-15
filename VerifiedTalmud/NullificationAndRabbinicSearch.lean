import VerifiedTalmud.Catalog
/-! 10a:1. Restrict attention to the nullification route, without evaluating other forms of removal. Assume an ordinary case subject to search and compare only the modeled obligations. -/
namespace Talmud.NullificationAndRabbinicSearch
open Catalog

def words : List String := ["בתרומה", "דרבנן", "בחמץ", "דאורייתא", "מי", "אמרינן", "אטו", "בדיקת", "חמץ", "דאורייתא", "דרבנן", "היא", "דמדאוריי'", "בביטול", "בעלמא", "סגי", "ליה"]

abbrev satisfiesSearchCase (rabbinic nullified searched : Bool) := nullified && (!rabbinic || searched)

theorem textualCase (s : Bool) :
    ((words.drop 6).take 6 = ["אטו", "בדיקת", "חמץ", "דאורייתא", "דרבנן", "היא"] ∧
     (words.drop 12).take 5 = ["דמדאוריי'", "בביטול", "בעלמא", "סגי", "ליה"]) ∧
    (satisfiesSearchCase false true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (n s : Bool) :
    ((words.drop 7).take 10 = ["בדיקת", "חמץ", "דאורייתא", "דרבנן", "היא", "דמדאוריי'", "בביטול", "בעלמא", "סגי", "ליה"]) ∧
    (satisfiesSearchCase true n s ≠ satisfiesSearchCase false n s ↔ n = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases s <;> decide

end Talmud.NullificationAndRabbinicSearch
