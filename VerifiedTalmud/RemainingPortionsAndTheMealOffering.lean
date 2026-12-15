import VerifiedTalmud.Catalog
/-! 79a:9–10. Group the diaphragm and both kidneys as the proposed remaining organs. Compare them with the already established fat case under the proposed rule. Model the inference from the exclusion of a meal offering alone. The closing question still seeks the scriptural basis. -/
namespace Talmud.RemainingPortionsAndTheMealOffering
open Catalog

def paragraph9 : List String := ["אשכחן", "חלב", "יותרת", "הכבד", "ושתי", "כליות", "מנא", "לן"]
def paragraph10 : List String := ["היכא", "אמרינן", "דזרקינן", "מדקתני", "ובמנחה", "אע\"פ", "שכולה", "קיימת", "לא", "יזרוק", "מנחה", "הוא", "דלא", "אבל", "יותרת", "הכבד", "ושתי", "הכליות", "שפיר", "דמי", "מנא", "לן"]

def words : List String := paragraph9 ++ paragraph10
abbrev inferredPermission (fat organs mealOnly : Bool) := (fat || organs) && !mealOnly

theorem textualCase  :
    ((words.drop 0).take 8 = ["אשכחן", "חלב", "יותרת", "הכבד", "ושתי", "כליות", "מנא", "לן"]) ∧
    (inferredPermission false true false = inferredPermission true false false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    ((words.drop 12).take 6 = ["ובמנחה", "אע\"פ", "שכולה", "קיימת", "לא", "יזרוק"] ∧
     (words.drop 21).take 9 = ["אבל", "יותרת", "הכבד", "ושתי", "הכליות", "שפיר", "דמי", "מנא", "לן"]) ∧
    (inferredPermission f true false ≠ inferredPermission f false false ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.RemainingPortionsAndTheMealOffering
