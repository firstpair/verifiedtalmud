import VerifiedTalmud.Catalog
/-! 102a:19–21. The exposition redirects the inclusive expression to distribution. The next baraita in turn treats both previous applications as known. The narrower possibility covers an impairment acquired later. The new application includes one present from the start. -/
namespace Talmud.DistributionToPriestsWithPriorImpairments
open Catalog

def paragraph19 : List String := ["בעלי", "מומין", "בין", "בעלי", "מומין", "כו':", "מנא", "ה\"מ", "דת\"ר", "(ויקרא", "ו,", "יא)", "כל", "זכר", "לרבות", "בעלי", "מומין"]
def paragraph20 : List String := ["למאי", "אי", "לאכילה", "הרי", "כבר", "נאמר", "(ויקרא", "כא,", "כב)", "לחם", "אלהיו", "מקדשי", "הקדשים", "יאכל", "אלא", "לחלוקה"]
def paragraph21 : List String := ["תניא", "אידך", "כל", "זכר", "לרבות", "בעלי", "מומין", "למאי", "אי", "לאכילה", "הרי", "כבר", "אמור", "אי", "לחלוקה", "הרי", "כבר", "אמור", "שיכול", "אין", "לי", "אלא", "תם", "ונעשה", "בעל", "מום", "בעל", "מום", "מעיקרו", "מנין", "ת\"ל", "כל", "זכר"]

def words : List String := paragraph19 ++ paragraph20 ++ paragraph21
abbrev scope70 (extended acquired : Bool) := extended || acquired

theorem textualCase  :
    ((words.drop 12).take 5 = ["כל", "זכר", "לרבות", "בעלי", "מומין"] ∧
     (words.drop 18).take 5 = ["אי", "לאכילה", "הרי", "כבר", "נאמר"] ∧
     (words.drop 31).take 2 = ["אלא", "לחלוקה"]) ∧
    (paragraph20.getLast? = some "לחלוקה" ∧ paragraph21.count "כבר" = 2 ∧ paragraph21.idxOf "לאכילה" < paragraph21.idxOf "לחלוקה") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    ((words.drop 55).take 11 = ["תם", "ונעשה", "בעל", "מום", "בעל", "מום", "מעיקרו", "מנין", "ת\"ל", "כל", "זכר"]) ∧
    ((scope70 false a ≠ scope70 true a) ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.DistributionToPriestsWithPriorImpairments
