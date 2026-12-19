import VerifiedTalmud.Catalog
/-! 3a:11–12. The flag says whose view; not fulfilled. Fulfilled. -/
namespace Talmud.HeadAndMostInSukkah
open Catalog

def paragraph11 : List String := ["ואלא", "קשיא", "מי", "שהיה"]
def paragraph12 : List String := ["לעולם", "בתרתי", "פליגי", "פליגי", "בסוכה", "קטנה", "ופליגי", "בסוכה", "גדולה", "וחסורי", "מיחסרא", "והכי", "קתני", "מי", "שהיה", "ראשו", "ורובו", "בסוכה", "ושולחנו", "בתוך", "הבית", "ב\"ש", "אומרים", "לא", "יצא", "וב\"ה", "אומרים", "יצא", "ושאינה", "מחזקת", "אלא", "כדי", "ראשו", "ורובו", "בלבד", "ב\"ש", "פוסלין", "ובית", "הלל", "מכשירין"]

def words : List String := paragraph11 ++ paragraph12
abbrev fulfilled4372 (hillel : Bool) : Bool := hillel

theorem textualCase  :
    ((words.drop 25).take 4 = ["ב\"ש", "אומרים", "לא", "יצא"]) ∧
    (fulfilled4372 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 29).take 3 = ["וב\"ה", "אומרים", "יצא"]) ∧
    (fulfilled4372 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HeadAndMostInSukkah
