import VerifiedTalmud.Catalog
/-! 23a:9–10. The first flag says the person meant to do something forbidden, the second that the act was possibly forbidden. Had only the woman been taught, one might say only intent for the forbidden needs forgiveness. Had only the piece been taught, one might say the woman, whose vow her husband annulled so that she did nothing forbidden, needs no forgiveness except for her intent. The Gemara concludes that all need it. -/
namespace Talmud.PossiblyForbiddenPieceNeedsForgiveness
open Catalog

def paragraph9 : List String := ["וכל", "הני", "למה", "לי", "צריכין", "דאי", "תנא", "גבי", "אשה", "התם", "הוא", "דבעיא", "כפרה", "וסליחה", "משום", "דמעיקרא", "לאיסורא", "איכוון", "אבל", "חתיכה", "ספק", "של", "חלב", "ספק", "של", "שומן", "דלהיתרא", "איכוין", "לא", "בעי", "כפרה", "וסליחה"]
def paragraph10 : List String := ["ואי", "איתמר", "הדא", "דאיכא", "איסורא", "אבל", "אשה", "דהפר", "לה", "בעלה", "דהתירא", "לא", "תיבעי", "כפרה", "וסליחה"]

def words : List String := paragraph9 ++ paragraph10
abbrev mightNeed (intendedForbidden possiblyForbidden : Bool) : Bool := intendedForbidden || possiblyForbidden

theorem textualCase (p : Bool) :
    ((words.drop 26).take 6 = ["דלהיתרא", "איכוין", "לא", "בעי", "כפרה", "וסליחה"]) ∧
    (mightNeed true p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (i : Bool) :
    ((words.drop 37).take 10 = ["אבל", "אשה", "דהפר", "לה", "בעלה", "דהתירא", "לא", "תיבעי", "כפרה", "וסליחה"]) ∧
    (mightNeed i false = i) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.PossiblyForbiddenPieceNeedsForgiveness
