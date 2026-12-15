import VerifiedTalmud.Catalog
/-! 16b:8–9. The other precedents are the blemished priest and the non-priest. Only the first has the transmission feature invoked here. Compare a private-only test with a broader one that admits the cited communal exception for impurity. Hold the other two precedents fixed. -/
namespace Talmud.TheScopeOfTheImpurityException
open Catalog

def paragraph8 : List String := ["מה", "לטמא", "שכן", "מטמא", "הנך", "יוכיחו", "וחזר", "הדין", "כו'", "הצד", "השוה", "שבהן", "שמוזהרין", "כו'"]
def paragraph9 : List String := ["ולפרוך", "מה", "להצד", "השוה", "שבהן", "שכן", "לא", "הותרו", "מכללן", "אצל", "כהן", "גדול", "בקרבן", "יחיד", "שם", "טומאה", "מיהא", "אישתראי"]

def words : List String := paragraph8 ++ paragraph9
abbrev common (impure blemished outsider : Bool) := impure && blemished && outsider
abbrev noException (privateOnly : Bool) := !(false || !privateOnly)

theorem textualCase  :
    ((words.drop 0).take 6 = ["מה", "לטמא", "שכן", "מטמא", "הנך", "יוכיחו"]) ∧
    (common true false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    ((words.drop 19).take 9 = ["שכן", "לא", "הותרו", "מכללן", "אצל", "כהן", "גדול", "בקרבן", "יחיד"] ∧
     (words.drop 28).take 4 = ["שם", "טומאה", "מיהא", "אישתראי"]) ∧
    (common (noException p) true true = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TheScopeOfTheImpurityException
