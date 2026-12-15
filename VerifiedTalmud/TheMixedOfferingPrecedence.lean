import VerifiedTalmud.Catalog
/-! 90a:13–15. True denotes a bird and false an animal. Restrict attention to accompanying offerings. The two same-kind cases have separate textual grounds. Test the three enumerated pairs. An unlisted reverse pair is outside this enumeration. -/
namespace Talmud.TheMixedOfferingPrecedence
open Catalog

def paragraph13 : List String := ["חטאת", "העוף", "קודמת", "כו':", "מנא", "ה\"מ", "דת\"ר", "(ויקרא", "ה,", "ח)", "והקריב", "את", "אשר", "לחטאת", "ראשונה", "מה", "ת\"ל", "שאין", "ת\"ל", "ללמד", "שתקרב", "ראשונה", "הרי", "כבר", "נאמר", "(ויקרא", "ה,", "י)", "ואת", "השני", "יעשה", "עולה"]
def paragraph14 : List String := ["אלא", "זה", "בנה", "אב", "לכל", "חטאות", "שיקדמו", "לעולה", "הבאות", "עמהן", "בין", "חטאת", "העוף", "לעולת", "העוף", "בין", "חטאת", "בהמה", "לעולת", "בהמה", "ואפי'", "חטאת", "העוף", "לעולת", "בהמה"]
def paragraph15 : List String := ["הלכך", "חטאת", "העוף", "לעולת", "העוף", "מואת", "השני", "חטאת", "בהמה", "לעולת", "בהמה", "מדרבי", "רחמנא", "חטאת", "העוף", "לעולת", "בהמה", "מזה", "בנה", "אב"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15
abbrev localRule (sinBird burntBird : Bool) := sinBird == burntBird
abbrev listed (sinBird burntBird : Bool) := localRule sinBird burntBird || (sinBird && !burntBird)

theorem textualCase (b : Bool) :
    ((words.drop 28).take 4 = ["ואת", "השני", "יעשה", "עולה"] ∧
     (words.drop 42).take 10 = ["בין", "חטאת", "העוף", "לעולת", "העוף", "בין", "חטאת", "בהמה", "לעולת", "בהמה"]) ∧
    (localRule b b = true ∧ listed b b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (s b : Bool) :
    ((words.drop 70).take 7 = ["חטאת", "העוף", "לעולת", "בהמה", "מזה", "בנה", "אב"]) ∧
    (listed s b ≠ localRule s b ↔ s = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases b <;> decide

end Talmud.TheMixedOfferingPrecedence
