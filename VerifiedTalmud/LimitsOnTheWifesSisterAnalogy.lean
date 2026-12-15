import VerifiedTalmud.Catalog
/-! 67b:12–14. Fix a prohibited relationship and track the two consequences attributed to deliberate and inadvertent transgression. Test the challenge to the analogy, without treating failure of the proof as validation of betrothal. -/
namespace Talmud.LimitsOnTheWifesSisterAnalogy
open Catalog

def paragraph12 : List String := ["ואימא", "אדי", "ואידי", "באחות", "אשה", "הא", "לכתחילה", "הא", "דיעבד", "אין", "הכי", "נמי"]
def paragraph13 : List String := ["אשכחן", "אחות", "אשה", "שאר", "עריות", "מנלן", "ילפינן", "מאחות", "אשה", "מה", "אחות", "אשה", "מיוחדת", "שהיא", "ערוה", "וחייבין", "על", "זדונה", "כרת", "ועל", "שגגתה", "חטאת", "ולא", "תפסי", "בה", "קידושין", "אף", "כל", "שהיא", "ערוה", "וחייבין", "על", "זדונה", "כרת", "ועל", "שגגתה", "חטאת", "לא", "תפסי", "בה", "קידושין"]
def paragraph14 : List String := ["בשלמא", "כולהו", "אתיין", "אלא", "אשת", "איש", "ואשת", "אח", "איכא", "למיפרך", "מה", "לאחות", "אשה", "שכן", "אין", "לה", "היתר", "במקום", "מצוה", "תאמר", "באשת", "אח", "שיש", "לה", "היתר", "במקום", "מצוה"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev candidate (intentional inadvertent : Bool) := intentional && inadvertent
abbrev unchallenged (intentional inadvertent exceptionCase : Bool) := candidate intentional inadvertent && !exceptionCase

theorem textualCase (d i : Bool) :
    ((words.drop 21).take 13 = ["מה", "אחות", "אשה", "מיוחדת", "שהיא", "ערוה", "וחייבין", "על", "זדונה", "כרת", "ועל", "שגגתה", "חטאת"]) ∧
    (candidate d i = false ↔ d = false ∨ i = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases i <;> decide

theorem consequence (d i : Bool) :
    ((words.drop 63).take 9 = ["מה", "לאחות", "אשה", "שכן", "אין", "לה", "היתר", "במקום", "מצוה"] ∧
     (words.drop 72).take 8 = ["תאמר", "באשת", "אח", "שיש", "לה", "היתר", "במקום", "מצוה"]) ∧
    (candidate d i ≠ unchallenged d i true ↔ d = true ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases i <;> decide

end Talmud.LimitsOnTheWifesSisterAnalogy
