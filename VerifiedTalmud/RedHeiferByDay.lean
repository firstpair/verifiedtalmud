import VerifiedTalmud.Catalog
/-! 42b:5–7. The flag says whether gathering ash. Valid for women. -/
namespace Talmud.RedHeiferByDay
open Catalog

def paragraph5 : List String := ["ומה", "ראית", "לרבות", "את", "אלו", "ולהוציא", "את", "אלו", "אחר", "שריבה", "הכתוב", "ומיעט", "אמרת", "הרי", "אנו", "למדין", "כולן", "מהזאת", "מימיה", "מה", "הזאת", "מימיה", "אינן", "כשרין", "באשה", "כבאיש", "ואין", "כשרין", "אלא", "ביום", "אף", "אני", "אביא", "שחיטתה", "וקבלת", "דמה", "והזאת", "דמה", "ושריפתה", "והשלכת", "עץ", "ארז", "ואזוב", "ושני", "תולעת"]
def paragraph6 : List String := ["הואיל", "ואין", "כשרין", "באשה", "כבאיש", "אין", "כשרין", "אלא", "ביום", "ומוציא", "אני", "אסיפת", "אפרה", "ומילוי", "מים", "וקידוש", "הואיל", "וכשרין", "באשה", "כבאיש", "כשרין", "נמי", "ביום", "ובלילה"]
def paragraph7 : List String := ["והאי", "מאי", "תיובתא", "אילימא", "מדפסולין", "באשה", "פסולין", "נמי", "בזר", "הזאת", "מימיה", "תוכיח", "שפסולין", "באשה", "וכשרין", "בזר"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev womanValid5022 (gathering : Bool) : Bool := gathering

theorem textualCase  :
    ((words.drop 45).take 9 = ["הואיל", "ואין", "כשרין", "באשה", "כבאיש", "אין", "כשרין", "אלא", "ביום"]) ∧
    (womanValid5022 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 54).take 7 = ["ומוציא", "אני", "אסיפת", "אפרה", "ומילוי", "מים", "וקידוש"]) ∧
    (womanValid5022 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RedHeiferByDay
