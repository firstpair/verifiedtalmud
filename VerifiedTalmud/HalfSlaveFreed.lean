import VerifiedTalmud.Catalog
/-! 41b:1. Formed to settle. Compelled to free him. -/
namespace Talmud.HalfSlaveFreed
open Catalog

def words : List String := ["בת", "חורין", "אי", "אפשר", "שכבר", "חציו", "עבד", "יבטל", "והלא", "לא", "נברא", "העולם", "אלא", "לפריה", "ורביה", "שנאמר", "(ישעיהו", "מה,", "יח)", "לא", "תוהו", "בראה", "לשבת", "יצרה", "אלא", "מפני", "תיקון", "העולם", "כופין", "את", "רבו", "ועושה", "אותו", "בן", "חורין", "וכותב", "שטר", "על", "חצי", "דמיו", "וחזרו", "ב\"ה", "להורות", "כדברי", "ב\"ש:"]

abbrev freed4510 : Bool := true

theorem textualCase  :
    ((words.drop 19).take 5 = ["לא", "תוהו", "בראה", "לשבת", "יצרה"]) ∧
    (freed4510 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 28).take 7 = ["כופין", "את", "רבו", "ועושה", "אותו", "בן", "חורין"]) ∧
    (freed4510 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HalfSlaveFreed
