import VerifiedTalmud.Catalog
/-! 26a:4–5. Fix ritual impurity and the lack of separation. A weekday already presents the obstacle identified here. Compare the right arising at separation alone. The uses allowed afterward may differ. -/
namespace Talmud.SeparationBeforeTheRightToUseTeruma
open Catalog

def paragraph4 : List String := ["ת\"ר", "אין", "מדליקין", "בטבל", "טמא", "בחול", "ואצ\"ל", "בשבת", "כיוצא", "בו", "אין", "מדליקין", "בנפט", "לבן", "בחול", "ואצ\"ל", "בשבת", "בשלמא", "נפט", "לבן", "מפני", "שהוא", "עף", "אבל", "טבל", "טמא", "מאי", "טעמא"]
def paragraph5 : List String := ["אמר", "קרא", "(במדבר", "יח,", "ח)", "ואני", "הנה", "נתתי", "לך", "את", "משמרת", "תרומותי", "בשתי", "תרומות", "הכתוב", "מדבר", "אחת", "תרומה", "טהורה", "ואחת", "תרומה", "טמאה", "מה", "תרומה", "טהורה", "אין", "לך", "בה", "אלא", "משעת", "הרמה", "ואילך", "אף", "תרומה", "טמאה", "אין", "לך", "בה", "אלא", "משעת", "הרמה", "ואילך:"]

def words : List String := paragraph4 ++ paragraph5
abbrev vested (separated _impure : Bool) := separated
abbrev blocked (separated impure sabbath : Bool) := !vested separated impure || sabbath

theorem textualCase (s : Bool) :
    ((words.drop 1).take 7 = ["אין", "מדליקין", "בטבל", "טמא", "בחול", "ואצ\"ל", "בשבת"]) ∧
    (blocked false true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    ((words.drop 40).take 10 = ["בשתי", "תרומות", "הכתוב", "מדבר", "אחת", "תרומה", "טהורה", "ואחת", "תרומה", "טמאה"] ∧
     (words.drop 60).take 10 = ["אף", "תרומה", "טמאה", "אין", "לך", "בה", "אלא", "משעת", "הרמה", "ואילך:"]) ∧
    (vested s true = vested s false ∧ (vested s true = true ↔ s = true)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SeparationBeforeTheRightToUseTeruma
