import VerifiedTalmud.Catalog
/-! 8b:3. Count endpoints of distinct terms, assuming all accepted terms were completed. The death is a reported sequence only. The one-term interpretation has one endpoint regardless of duration. The objection concerns the language of completing the series. -/
namespace Talmud.CompletionOfMultipleNaziriteTerms
open Catalog

def words : List String := ["אא\"ב", "נזירות", "קא", "מקבל", "עליה", "היינו", "טעמא", "דכיון", "דהשלים", "מת", "אלא", "א\"א", "חדא", "נזירות", "קבל", "עילויה", "מי", "הוי", "השלמה", "כלל"]

abbrev distinctCompletions (many : Bool) (terms : Nat) := if many then terms else 1

theorem textualCase (n : Nat) :
    ((words.drop 0).take 5 = ["אא\"ב", "נזירות", "קא", "מקבל", "עליה"] ∧
     (words.drop 7).take 3 = ["דכיון", "דהשלים", "מת"]) ∧
    (1 < distinctCompletions true n ↔ 2 ≤ n) := by
  refine ⟨by decide, ?_⟩
  simp [distinctCompletions] <;> omega

theorem consequence (n : Nat) :
    ((words.drop 10).take 10 = ["אלא", "א\"א", "חדא", "נזירות", "קבל", "עילויה", "מי", "הוי", "השלמה", "כלל"]) ∧
    (1 < n → distinctCompletions false n < distinctCompletions true n) := by
  refine ⟨by decide, ?_⟩
  simp [distinctCompletions]

end Talmud.CompletionOfMultipleNaziriteTerms
