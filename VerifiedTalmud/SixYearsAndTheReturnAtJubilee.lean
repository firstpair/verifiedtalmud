import VerifiedTalmud.Catalog
/-! 15a:19–22. Measure years after piercing until Jubilee and compare the rejected ceiling with the stated endpoint. Ignore independent causes of release. Both alternatives permit release at Jubilee if it occurs sooner. -/
namespace Talmud.SixYearsAndTheReturnAtJubilee
open Catalog

def paragraph19 : List String := ["ואיצטריך", "למיכתב", "מכרוהו", "בית", "דין", "ואיצטריך", "למיכתב", "נרצע", "דאי", "אשמעינן", "מכרוהו", "ב\"ד", "משום", "דלא", "מטאי", "זמניה", "אבל", "נרצע", "דמטאי", "זמניה", "אימא", "ניקנסיה"]
def paragraph20 : List String := ["ואי", "אשמעינן", "נרצע", "משום", "דעבד", "ליה", "שש", "אבל", "מכרוהו", "ב\"ד", "דלא", "עבד", "ליה", "שש", "אימא", "לא", "צריכא"]
def paragraph21 : List String := ["ואיצטריך", "למיכתב", "ושבתם", "ואיצטריך", "למיכתב", "לעולם", "דאי", "כתב", "רחמנא", "לעולם", "הוה", "אמינא", "לעולם", "ממש", "כתב", "רחמנא", "ושבתם"]
def paragraph22 : List String := ["ואי", "כתב", "רחמנא", "ושבתם", "הוה", "אמינא", "ה\"מ", "היכא", "דלא", "עבד", "שש", "אבל", "היכא", "דעבד", "שש", "לא", "יהא", "סופו", "חמור", "מתחלתו", "מה", "תחלתו", "שש", "אף", "סופו", "נמי", "שש", "קמשמע", "לן", "לעולם", "לעולמו", "של", "יובל"]

def words : List String := paragraph19 ++ paragraph20 ++ paragraph21 ++ paragraph22
abbrev hypothetical (remaining : Nat) := min 6 remaining
abbrev actual (remaining : Nat) := remaining

theorem textualCase (n : Nat) :
    ((words.drop 76).take 7 = ["מה", "תחלתו", "שש", "אף", "סופו", "נמי", "שש"] ∧
     (words.drop 85).take 4 = ["לעולם", "לעולמו", "של", "יובל"]) ∧
    (hypothetical n < actual n ↔ 6 < n) := by
  refine ⟨by decide, ?_⟩
  unfold hypothetical actual
  omega

theorem consequence (n : Nat) :
    ((words.drop 39).take 3 = ["ואיצטריך", "למיכתב", "ושבתם"] ∧
     (words.drop 53).take 3 = ["כתב", "רחמנא", "ושבתם"] ∧
     (words.drop 71).take 5 = ["לא", "יהא", "סופו", "חמור", "מתחלתו"]) ∧
    (hypothetical n = actual n ↔ n ≤ 6) := by
  refine ⟨by decide, ?_⟩
  unfold hypothetical actual
  omega

end Talmud.SixYearsAndTheReturnAtJubilee
