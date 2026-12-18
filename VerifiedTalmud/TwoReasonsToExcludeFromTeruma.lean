import VerifiedTalmud.Catalog
/-! 87a:16 and 87b:1. Testing the two one-clause readings. -/
namespace Talmud.TwoReasonsToExcludeFromTeruma
open Catalog

def opening : List String := ["ואיצטריך", "למכתב", "מעוברת", "ואיצטריך", "למכתב", "וזרע", "אין", "לה", "דאי", "כתב", "רחמנא", "וזרע", "אין", "לה", "מעיקרא", "חד", "גופא", "והשתא", "תרי", "גופי", "אבל", "מעוברת", "דמעיקרא", "חד", "גופא", "והשתא", "חד", "גופא", "אימא", "תיכול", "צריכא", "ואי", "כתב", "רחמנא", "מעוברת", "דמעיקרא", "גופא"]
def continuation : List String := ["סריקא", "והשתא", "גופא", "מליא", "אבל", "זרע", "אין", "לה", "דמעיקרא", "גופא", "סריקא", "והשתא", "גופא", "סריקא", "אימא", "לא", "צריכא:"]

abbrev excluded1759 (childClause pregnancyClause child pregnant : Bool) :=
  (childClause && child) || (pregnancyClause && pregnant)
theorem textualCase (c p : Bool) :
    ((opening.take 8 = ["ואיצטריך","למכתב","מעוברת","ואיצטריך","למכתב","וזרע","אין","לה"]) ∧
    (opening.drop 25).take 6 = ["והשתא","חד","גופא","אימא","תיכול","צריכא"]) ∧
    (excluded1759 true false c p ≠ excluded1759 true true c p ↔ c = false ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases p <;> decide
theorem consequence (c p : Bool) :
    ((opening.drop 35 ++ continuation.take 5 = ["דמעיקרא","גופא","סריקא","והשתא","גופא","מליא","אבל"]) ∧
    continuation.drop 11 = ["והשתא","גופא","סריקא","אימא","לא","צריכא:"]) ∧
    (excluded1759 false true c p ≠ excluded1759 true true c p ↔ c = true ∧ p = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases p <;> decide

end Talmud.TwoReasonsToExcludeFromTeruma
