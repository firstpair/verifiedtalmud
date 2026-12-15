import VerifiedTalmud.Catalog
/-! 64b:10–11. Fix the custodian as a ger toshav. Compare the cases expressly extended to the opposing local majorities. Read the closing pairs in normal order after isolating them from each clause. Wine becomes the subject and oil the standard. -/
namespace Talmud.BriefCustodyAndLongDeposit
open Catalog

def paragraph10 : List String := ["מייחדין", "אצלו", "יין", "ואין", "מפקידין", "אצלו", "יין", "ואפי'", "בעיר", "שרובה", "ישראל", "אבל", "מייחדין", "אצלו", "יין", "ואפי'", "בעיר", "שרובה", "עובדי", "כוכבים", "שמנו", "כיינו"]
def paragraph11 : List String := ["שמנו", "כיינו", "ס\"ד", "שמן", "מי", "קא", "הוי", "יין", "נסך", "אלא", "יינו", "כשמנו"]

def words : List String := paragraph10 ++ paragraph11
abbrev allowed (brief _jewishMajority : Bool) := brief
abbrev transmitted := paragraph10.reverse.take 2
abbrev corrected := paragraph11.reverse.take 2

theorem textualCase (j : Bool) :
    ((words.drop 0).take 7 = ["מייחדין", "אצלו", "יין", "ואין", "מפקידין", "אצלו", "יין"] ∧
     (words.drop 7).take 4 = ["ואפי'", "בעיר", "שרובה", "ישראל"] ∧
     (words.drop 11).take 9 = ["אבל", "מייחדין", "אצלו", "יין", "ואפי'", "בעיר", "שרובה", "עובדי", "כוכבים"]) ∧
    (allowed true j = true ∧ allowed false j = false) := by
  refine ⟨by decide, ?_⟩
  cases j <;> decide

theorem consequence  :
    ((words.drop 22).take 3 = ["שמנו", "כיינו", "ס\"ד"] ∧
     (words.drop 31).take 3 = ["אלא", "יינו", "כשמנו"]) ∧
    (transmitted.reverse = ["שמנו","כיינו"] ∧ corrected.reverse = ["יינו","כשמנו"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BriefCustodyAndLongDeposit
