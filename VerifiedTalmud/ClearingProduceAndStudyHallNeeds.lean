import VerifiedTalmud.Catalog
/-! 36a:6–7. Hold produce loss fixed in the Festival case. Both arguments start with the same restriction on these modes of removal. Fix the second case without produce loss. Vary interruption of study and retain both proposed readings. -/
namespace Talmud.ClearingProduceAndStudyHallNeeds
open Catalog

def paragraph6 : List String := ["הכא", "(תנן)", "לא", "ישלשלם", "בחבל", "בחלונות", "ולא", "יורידם", "דרך", "סולמות", "התם", "מאי", "הכא", "ביום", "טוב", "הוא", "דאסור", "דליכא", "בטול", "בית", "המדרש", "אבל", "שבת", "דאיכא", "בטול", "בית", "המדרש", "שפיר", "דמי"]
def paragraph7 : List String := ["או", "דלמא", "הכא", "דאיכא", "הפסד", "פירות", "אמרת", "לא", "התם", "דליכא", "הפסד", "פירות", "לא", "כל", "שכן", "תיקו:"]

def words : List String := paragraph6 ++ paragraph7
abbrev proposedLeave (interruption prioritizeStudy : Bool) := interruption && prioritizeStudy

theorem textualCase (p : Bool) :
    ((words.drop 2).take 8 = ["לא", "ישלשלם", "בחבל", "בחלונות", "ולא", "יורידם", "דרך", "סולמות"] ∧
     (words.drop 17).take 4 = ["דליכא", "בטול", "בית", "המדרש"]) ∧
    (proposedLeave false p = false ∧ proposedLeave true p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (i : Bool) :
    ((words.drop 21).take 8 = ["אבל", "שבת", "דאיכא", "בטול", "בית", "המדרש", "שפיר", "דמי"] ∧
     (words.drop 37).take 8 = ["התם", "דליכא", "הפסד", "פירות", "לא", "כל", "שכן", "תיקו:"]) ∧
    (proposedLeave i true ≠ proposedLeave i false ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.ClearingProduceAndStudyHallNeeds
