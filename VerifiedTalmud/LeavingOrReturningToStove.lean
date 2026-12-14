import VerifiedTalmud.Catalog
/-! 36b:5–6. The first flag marks the house of Hillel. The second marks a cooked dish as against hot water. In both clauses the house of Hillel permits and the house of Shammai does not. -/
namespace Talmud.LeavingOrReturningToStove
open Catalog

def paragraph5 : List String := ["ת\"ש", "מדקתני", "תרי", "בבי", "במתני'", "ב\"ש", "אומרים", "חמין", "אבל", "לא", "תבשיל", "ובית", "הלל", "אומרים", "חמין", "ותבשיל", "ב\"ש", "אומרים", "נוטלין", "אבל", "לא", "מחזירין", "וב\"ה", "אומרים", "אף", "מחזירין", "אי", "אמרת", "בשלמא", "לשהות", "תנן", "הכי", "קתני", "כירה", "שהסיקוה", "בקש", "ובגבבא", "משהין", "עליה", "תבשיל", "בגפת", "ובעצים", "לא", "ישהא", "עד", "שיגרוף", "או", "עד", "שיתן", "אפר", "ומה", "הן", "משהין", "בית", "שמאי", "אומרים", "חמין", "אבל", "לא", "תבשיל", "וב\"ה", "אומרים", "חמין", "ותבשיל", "וכי", "היכי", "דפליגי", "בלשהות", "פליגי", "נמי", "בלהחזיר", "שבית", "שמאי", "אומרים", "נוטלין", "אבל", "לא", "מחזירין", "ובית", "הלל", "אומרים", "אף", "מחזירין"]
def paragraph6 : List String := ["אלא", "אי", "אמרת", "להחזיר", "תנן", "הכי", "קתני", "כירה", "שהסיקוה", "בקש", "ובגבבא", "מחזירין", "עליה", "תבשיל", "בגפת", "ובעצים", "לא", "יחזיר", "עד", "שיגרוף", "או", "עד", "שיתן", "אפר", "ומה", "הן", "מחזירין", "בית", "שמאי", "אומרים", "חמין", "אבל", "לא", "תבשיל", "ובית", "הלל", "אומרים", "חמין", "ותבשיל", "בית", "שמאי", "אומרים", "נוטלין", "אבל", "לא", "מחזירין", "ובית", "הלל", "אומרים", "אף", "מחזירין", "הא", "תו", "למה", "לי"]

def words : List String := paragraph5 ++ paragraph6
abbrev allowed (hillel cookedDish : Bool) := hillel || !cookedDish
abbrev mayReturn (hillel : Bool) := hillel

theorem textualCase (d : Bool) :
    ((words.drop 7).take 4 = ["חמין", "אבל", "לא", "תבשיל"]) ∧
    (allowed false d = true ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (h : Bool) :
    ((words.drop 18).take 4 = ["נוטלין", "אבל", "לא", "מחזירין"]) ∧
    (mayReturn h = allowed h true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.LeavingOrReturningToStove
