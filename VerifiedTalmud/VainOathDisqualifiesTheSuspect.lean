import VerifiedTalmud.Catalog
/-! 46b:9–10. The first flag says the false oath was a vain oath, the second that the oath could have been sworn truthfully. Even a false oath with no money at stake, a mere denial of fact, disqualifies him. A man liable for an oath on an utterance may have sworn truthfully and later failed to keep it, so it is not counted. -/
namespace Talmud.VainOathDisqualifiesTheSuspect
open Catalog

def paragraph9 : List String := ["לא", "מיבעיא", "קאמר", "לא", "מיבעיא", "הנך", "דאית", "בהו", "כפירת", "ממון", "אלא", "אפילו", "הא", "נמי", "דכפירת", "דברים", "בעלמא", "הוא", "לא", "מהימן"]
def paragraph10 : List String := ["וליתני", "נמי", "שבועת", "בטוי", "כי", "קתני", "שבועה", "דכי", "קא", "משתבע", "בשקרא", "קא", "משתבע", "אבל", "שבועת", "בטוי", "דאיכא", "למימר", "דבקושטא", "קא", "משתבע", "לא", "קתני"]

def words : List String := paragraph9 ++ paragraph10
abbrev disqualifies (vainOath couldBeTrue : Bool) : Bool := vainOath || !couldBeTrue

theorem textualCase (c : Bool) :
    ((words.drop 11).take 9 = ["אפילו", "הא", "נמי", "דכפירת", "דברים", "בעלמא", "הוא", "לא", "מהימן"]) ∧
    (disqualifies true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (x : Bool) :
    ((words.drop 33).take 10 = ["אבל", "שבועת", "בטוי", "דאיכא", "למימר", "דבקושטא", "קא", "משתבע", "לא", "קתני"]) ∧
    (disqualifies false true = false) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.VainOathDisqualifiesTheSuspect
