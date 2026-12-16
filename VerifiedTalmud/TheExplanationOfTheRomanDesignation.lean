import VerifiedTalmud.Catalog
/-! 80a:10. The passage attributes the designation to the absence of both distinctive writing and language. Model the reported rationale without making a historical claim. Either feature alone blocks the stated double absence. No converse rule about kingdoms is assumed. -/
namespace Talmud.TheExplanationOfTheRomanDesignation
open Catalog

def words : List String := ["גמ׳", "מאי", "מלכות", "שאינה", "הוגנת", "מלכות", "הרומיים", "ואמאי", "קרי", "לה", "מלכות", "שאינה", "הוגנת", "משום", "דאין", "להם", "לא", "כתב", "ולא", "לשון"]

abbrev reason107 (script language : Bool) := !script && !language

theorem textualCase (s l : Bool) :
    ((words.drop 2).take 5 = ["מלכות", "שאינה", "הוגנת", "מלכות", "הרומיים"] ∧
     (words.drop 13).take 7 = ["משום", "דאין", "להם", "לא", "כתב", "ולא", "לשון"]) ∧
    (s ≠ l → reason107 s l = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases l <;> decide

theorem consequence (s l : Bool) :
    ((words.drop 16).take 4 = ["לא", "כתב", "ולא", "לשון"]) ∧
    (reason107 s l = false ↔ s = true ∨ l = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases l <;> decide

end Talmud.TheExplanationOfTheRomanDesignation
