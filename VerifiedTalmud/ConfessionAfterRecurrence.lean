import VerifiedTalmud.Catalog
/-! 86b:12. Model the opening view only. Repetition of the underlying offense distinguishes the two cases. The quoted criticism targets renewed confession without recurrence. The other case makes renewed confession obligatory. -/
namespace Talmud.ConfessionAfterRecurrence
open Catalog

def words : List String := ["ת\"ר", "עבירות", "שהתודה", "עליהן", "יוה\"כ", "זה", "לא", "יתודה", "עליהן", "יום", "הכפורים", "אחר", "ואם", "שנה", "בהן", "צריך", "להתודות", "יוה\"כ", "אחר", "ואם", "לא", "שנה", "בהן", "וחזר", "והתודה", "עליהן", "עליו", "הכתוב", "אומר", "(משלי", "כו,", "יא)", "ככלב", "שב", "על", "קיאו", "כסיל", "שונה", "באולתו"]

abbrev follows69 (repeated confessed : Bool) := repeated = confessed

theorem textualCase (r : Bool) :
    ((words.drop 1).take 11 = ["עבירות", "שהתודה", "עליהן", "יוה\"כ", "זה", "לא", "יתודה", "עליהן", "יום", "הכפורים", "אחר"] ∧
     (words.drop 12).take 7 = ["ואם", "שנה", "בהן", "צריך", "להתודות", "יוה\"כ", "אחר"]) ∧
    ((follows69 r true ↔ r = true) ∧ (follows69 r false ↔ r = false)) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (c : Bool) :
    ((words.drop 19).take 7 = ["ואם", "לא", "שנה", "בהן", "וחזר", "והתודה", "עליהן"] ∧
     (words.drop 32).take 7 = ["ככלב", "שב", "על", "קיאו", "כסיל", "שונה", "באולתו"]) ∧
    (¬ (follows69 true c ∧ follows69 false c)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ConfessionAfterRecurrence
