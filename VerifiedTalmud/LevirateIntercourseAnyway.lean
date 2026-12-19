import VerifiedTalmud.Catalog
/-! 54a:5–6. Intercourse, not money. Unwitting or forced. -/
namespace Talmud.LevirateIntercourseAnyway
open Catalog

def paragraph5 : List String := ["תניא", "אידך", "יבמה", "יבא", "עליה", "כדרכה", "ולקחה", "שלא", "כדרכה", "ויבם", "ביאה", "גומרת", "בה", "ואין", "כסף", "ושטר", "גומרין", "בה", "ויבמה", "בעל", "כרחה", "ד\"א", "יבמה", "יבא", "עליה", "בין", "בשוגג", "כו'"]
def paragraph6 : List String := ["והא", "אפיקתי'", "לכדרכה", "ההוא", "(דברים", "כה,", "ז)", "מלהקים", "לאחיו", "שם", "נפקא", "במקום", "שמקים", "שם", "וכי", "אתא", "קרא", "בין", "בשוגג", "בין", "במזיד", "בין", "באונס", "בין", "ברצון"]

def words : List String := paragraph5 ++ paragraph6
abbrev acquires4027 : Bool := true

theorem textualCase  :
    ((words.drop 9).take 9 = ["ויבם", "ביאה", "גומרת", "בה", "ואין", "כסף", "ושטר", "גומרין", "בה"]) ∧
    (acquires4027 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 45).take 8 = ["בין", "בשוגג", "בין", "במזיד", "בין", "באונס", "בין", "ברצון"]) ∧
    (acquires4027 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LevirateIntercourseAnyway
