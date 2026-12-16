import VerifiedTalmud.Catalog
/-! 78a:2–4. Use tenths of an ephah for both portions of the thanksgiving offering. The matching concerns flour volume, independently of the number of loaves. The mixed derivation suffices if it does not count as a prior comparison. Otherwise the independent amplification supplies the alternative route. -/
namespace Talmud.MatchingFlourMeasuresByTwoRoutes
open Catalog

def paragraph2 : List String := ["למדנו", "עשרה", "לחמץ", "עשרה", "למצה", "מנין", "תלמוד", "לאמר", "(ויקרא", "ז,", "יג)", "על", "חלות", "לחם", "חמץ", "כנגד", "חמץ", "הבא", "מצה"]
def paragraph3 : List String := ["וכי", "דבר", "הלמד", "בהיקש", "חוזר", "ומלמד", "בהיקש", "הימנו", "ודבר", "אחר", "הוא", "וכל", "הימנו", "ודבר", "אחר", "לא", "הוי", "היקש"]
def paragraph4 : List String := ["הניחא", "למאן", "דאמר", "לא", "הוי", "היקש", "אלא", "למאן", "דאמר", "הוי", "היקש", "מאי", "איכא", "למימר", "תביאו", "רבויא", "היא:"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev license147 (mixedCounts amplification : Bool) := !mixedCounts || amplification

theorem textualCase (leavened unleavened : Nat) :
    ((words.drop 0).take 6 = ["למדנו", "עשרה", "לחמץ", "עשרה", "למצה", "מנין"] ∧
     (words.drop 15).take 4 = ["כנגד", "חמץ", "הבא", "מצה"]) ∧
    (leavened = 10 → unleavened = leavened → leavened + unleavened = 20) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (c : Bool) :
    ((words.drop 19).take 7 = ["וכי", "דבר", "הלמד", "בהיקש", "חוזר", "ומלמד", "בהיקש"] ∧
     (words.drop 30).take 7 = ["וכל", "הימנו", "ודבר", "אחר", "לא", "הוי", "היקש"] ∧
     (words.drop 51).take 3 = ["תביאו", "רבויא", "היא:"]) ∧
    (license147 c false ≠ license147 c true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.MatchingFlourMeasuresByTwoRoutes
