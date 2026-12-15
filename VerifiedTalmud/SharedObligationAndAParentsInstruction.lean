import VerifiedTalmud.Catalog
/-! 32a:14–16. Use the priest’s prohibited impurity and withholding an obligatory return as separate conflicts. The teaching denies an override in each. Compare a hypothetical parental override with the stated conclusion for these two conflicts only. -/
namespace Talmud.SharedObligationAndAParentsInstruction
open Catalog

def paragraph14 : List String := ["בבית", "הקברות", "לא", "יטמא", "לה:", "ת\"ר", "מנין", "שאם", "אמר", "לו", "אביו", "היטמא", "או", "שאמר", "לו", "אל", "תחזיר", "שלא", "ישמע", "לו", "שנאמר", "(ויקרא", "יט,", "ג)", "איש", "אמו", "ואביו", "תיראו", "ואת", "שבתותי", "תשמרו", "אני", "ה'", "כולכם", "חייבין", "בכבודי"]
def paragraph15 : List String := ["טעמא", "דכתב", "רחמנא", "את", "שבתותי", "תשמרו", "הא", "לאו", "הכי", "הוה", "אמינא", "צייתא", "ליה", "ואמאי", "האי", "עשה", "והאי", "לא", "תעשה", "ועשה", "ולא", "אתי", "עשה", "ודחי", "את", "לא", "תעשה", "ועשה"]
def paragraph16 : List String := ["איצטריך", "ס\"ד", "אמינא", "הואיל", "והוקש", "כיבוד", "אב", "ואם", "לכבודו", "של", "מקום", "שנאמר", "כאן", "(שמות", "כ,", "יא)", "כבד", "את", "אביך", "ואת", "אמך", "ונאמר", "להלן", "(משלי", "ג,", "ט)", "כבד", "את", "ה'", "מהונך", "הלכך", "לציית", "ליה", "קמ\"ל", "דלא", "לשמע", "ליה:"]

def words : List String := paragraph14 ++ paragraph15 ++ paragraph16
abbrev conflict (impurity withhold : Bool) := impurity || withhold
abbrev obey (impurity withhold overrideAllowed : Bool) := !conflict impurity withhold || overrideAllowed

theorem textualCase  :
    ((words.drop 10).take 10 = ["אביו", "היטמא", "או", "שאמר", "לו", "אל", "תחזיר", "שלא", "ישמע", "לו"] ∧
     (words.drop 33).take 3 = ["כולכם", "חייבין", "בכבודי"]) ∧
    (obey true false false = false ∧ obey false true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (i w : Bool) :
    ((words.drop 67).take 8 = ["הואיל", "והוקש", "כיבוד", "אב", "ואם", "לכבודו", "של", "מקום"] ∧
     (words.drop 94).take 7 = ["הלכך", "לציית", "ליה", "קמ\"ל", "דלא", "לשמע", "ליה:"]) ∧
    (obey i w true ≠ obey i w false ↔ i = true ∨ w = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases w <;> decide

end Talmud.SharedObligationAndAParentsInstruction
