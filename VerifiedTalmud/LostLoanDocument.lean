import VerifiedTalmud.Catalog
/-! 168b:10. The flag says whether sale document. Written. -/
namespace Talmud.LostLoanDocument
open Catalog

def words : List String := ["תנו", "רבנן", "הרי", "שבא", "ואמר", "אבד", "שטר", "חובי", "אע\"פ", "שאמרו", "עדים", "אנו", "כתבנו", "וחתמנו", "ונתננו", "לו", "אין", "כותבין", "לו", "את", "השטר", "בד\"א", "בשטרי", "הלואה", "אבל", "שטרי", "מקח", "וממכר", "כותבין", "חוץ", "מן", "האחריות", "שבו"]

abbrev rewritten5654 (sale : Bool) : Bool := sale

theorem textualCase  :
    ((words.drop 16).take 5 = ["אין", "כותבין", "לו", "את", "השטר"]) ∧
    (rewritten5654 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 24).take 5 = ["אבל", "שטרי", "מקח", "וממכר", "כותבין"]) ∧
    (rewritten5654 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LostLoanDocument
