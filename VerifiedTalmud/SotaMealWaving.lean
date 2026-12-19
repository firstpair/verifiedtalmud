import VerifiedTalmud.Catalog
/-! 19a:7. Waves. Priests eat. -/
namespace Talmud.SotaMealWaving
open Catalog

def words : List String := ["מתני׳", "היה", "נוטל", "את", "מנחתה", "מתוך", "כפיפה", "מצרית", "ונותנה", "לתוך", "כלי", "שרת", "ונותנה", "על", "ידה", "וכהן", "מניח", "ידו", "מתחתיה", "ומניפה", "הניף", "והגיש", "קמץ", "והקטיר", "והשאר", "נאכל", "לכהנים"]

abbrev waved5056 : Bool := true

theorem textualCase  :
    ((words.drop 15).take 5 = ["וכהן", "מניח", "ידו", "מתחתיה", "ומניפה"]) ∧
    (waved5056 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 24).take 3 = ["והשאר", "נאכל", "לכהנים"]) ∧
    (waved5056 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SotaMealWaving
