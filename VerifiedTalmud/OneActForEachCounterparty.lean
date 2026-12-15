import VerifiedTalmud.Catalog
/-! 13a:19–21. Follow the aligned explanation assigning money in the second case and pulling for the counterpart. Each case has a sufficient single act. Compare identical inputs under the two assigned modes. A lone act distinguishes the rules. -/
namespace Talmud.OneActForEachCounterparty
open Catalog

def paragraph19 : List String := ["ואימא", "מיד", "עובד", "כוכבים", "כלל", "כלל", "לא", "אמרי", "לא", "ס\"ד", "ק\"ו", "הוא", "אם", "גופו", "קונה", "ממונו", "לא", "כ\"ש"]
def paragraph20 : List String := ["ואימא", "מיד", "עובד", "כוכבים", "עד", "דאיכא", "תרתי", "אמרי", "ולאו", "ק\"ו", "הוא", "גופו", "באחת", "ממונו", "בשתים", "ואימא", "או", "בהא", "או", "בהא", "דומיא", "דעמיתך"]
def paragraph21 : List String := ["מה", "עמיתך", "בחדא", "אף", "עובד", "כוכבים", "נמי", "בחדא"]

def words : List String := paragraph19 ++ paragraph20 ++ paragraph21
abbrev acquire (counterpart money pulling : Bool) := if counterpart then pulling else money

theorem textualCase (p : Bool) :
    ((words.drop 18).take 7 = ["ואימא", "מיד", "עובד", "כוכבים", "עד", "דאיכא", "תרתי"] ∧
     (words.drop 29).take 4 = ["גופו", "באחת", "ממונו", "בשתים"] ∧
     (words.drop 43).take 5 = ["אף", "עובד", "כוכבים", "נמי", "בחדא"]) ∧
    (acquire false true p = true ∧ acquire true p true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (m p : Bool) :
    ((words.drop 33).take 5 = ["ואימא", "או", "בהא", "או", "בהא"] ∧
     (words.drop 40).take 3 = ["מה", "עמיתך", "בחדא"]) ∧
    (acquire true m p ≠ acquire false m p ↔ m ≠ p) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases p <;> decide

end Talmud.OneActForEachCounterparty
