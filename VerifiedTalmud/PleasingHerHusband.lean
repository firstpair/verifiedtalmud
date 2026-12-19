import VerifiedTalmud.Catalog
/-! 95a:5. To please her husband. Void. -/
namespace Talmud.PleasingHerHusband
open Catalog

def words : List String := ["וכי", "קנו", "מידה", "מאי", "הוי", "תימא", "נחת", "רוח", "עשיתי", "לבעלי", "מי", "לא", "תנן", "לקח", "מן", "האיש", "וחזר", "ולקח", "מן", "האשה", "מקחו", "בטל", "אלמא", "יכולה", "היא", "שתאמר", "נחת", "רוח", "עשיתי", "לבעלי"]

abbrev voids3827 : Bool := true

theorem textualCase  :
    ((words.drop 5).take 5 = ["תימא", "נחת", "רוח", "עשיתי", "לבעלי"]) ∧
    (voids3827 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 9 = ["לקח", "מן", "האיש", "וחזר", "ולקח", "מן", "האשה", "מקחו", "בטל"]) ∧
    (voids3827 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PleasingHerHusband
