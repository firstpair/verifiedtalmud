import VerifiedTalmud.Catalog
/-! 100a:11–12. Not; met mitzva yes. Asked. -/
namespace Talmud.NaziriteMetMitzva
open Catalog

def paragraph11 : List String := ["לאביו", "אינו", "מטמא", "אבל", "מטמא", "הוא", "למת", "מצוה", "לאמו", "היה", "כהן", "והוא", "נזיר", "לאמו", "הוא", "דאינו", "מטמא", "אבל", "מטמא", "הוא", "למת", "מצוה", "לאחיו", "שאם", "היה", "כ\"ג", "והוא", "נזיר", "לאחיו", "הוא", "דאינו", "מטמא", "אבל", "מטמא", "הוא", "למת", "מצוה"]
def paragraph12 : List String := ["ולאחותו", "מה", "ת\"ל", "הרי", "שהלך", "לשחוט", "את", "פסחו", "ולמול", "את", "בנו", "ושמע", "שמת", "לו", "מת", "יכול", "יטמא", "אמרת", "לא", "יטמא", "יכול", "כשם", "שאין", "מטמא", "לאחותו", "כך", "אינו", "מטמא", "למת", "מצוה", "תלמוד", "לומר", "ולאחותו", "לאחותו", "לא", "יטמא", "אבל", "יטמא", "הוא", "למת", "מצוה"]

def words : List String := paragraph11 ++ paragraph12
abbrev defiles5642 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 8 = ["לאביו", "אינו", "מטמא", "אבל", "מטמא", "הוא", "למת", "מצוה"]) ∧
    (defiles5642 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 37).take 3 = ["ולאחותו", "מה", "ת\"ל"]) ∧
    (defiles5642 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NaziriteMetMitzva
