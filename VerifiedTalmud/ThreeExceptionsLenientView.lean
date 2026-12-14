import VerifiedTalmud.Catalog
/-! 93b:5–6. The first flag marks one of the three exceptions and the second marks Ravina. Rav Aḥa and Ravina both have namesakes and are not linked. One view holds that the coals draw the blood out and the other that they seal it in. -/
namespace Talmud.ThreeExceptionsLenientView
open Catalog

def paragraph5 : List String := ["אומצי", "ביעי", "ומזרקי", "פליגי", "בה", "רב", "אחא", "ורבינא", "בכל", "התורה", "כולה", "רבינא", "לקולא", "ורב", "אחא", "לחומרא", "והלכתא", "כרבינא", "לקולא", "לבר", "מהני", "תלת", "דרב", "אחא", "לקולא", "ורבינא", "לחומרא", "והלכתא", "כרב", "אחא", "לקולא"]
def paragraph6 : List String := ["אומצא", "דאסמיק", "חתכה", "ומלחה", "אפילו", "לקדרה", "נמי", "שפיר", "דמי", "תלייה", "נמי", "בשפודא", "דאיב", "דמא", "אגומרי", "פליגי", "בה", "רב", "אחא", "ורבינא", "חד", "אמר", "משאב", "שאיבי", "ליה", "וחד", "אמר", "מצמת", "צמתי", "ליה", "וכן", "ביעי", "וכן", "מזרקי"]

def words : List String := paragraph5 ++ paragraph6
abbrev lenient (exception ravina : Bool) := if exception then !ravina else ravina
abbrev permitted (coalsDraw : Bool) := coalsDraw

theorem textualCase (e r : Bool) :
    ((words.drop 19).take 3 = ["לבר", "מהני", "תלת"]) ∧
    (lenient e r = true ↔ e ≠ r) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases r <;> decide

theorem consequence (c : Bool) :
    ((words.drop 51).take 10 = ["חד", "אמר", "משאב", "שאיבי", "ליה", "וחד", "אמר", "מצמת", "צמתי", "ליה"]) ∧
    (permitted c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ThreeExceptionsLenientView
