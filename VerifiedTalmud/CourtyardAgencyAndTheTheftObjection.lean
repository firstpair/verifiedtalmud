import VerifiedTalmud.Catalog
/-! 10b:9–10. Fix the baraita’s inclusion of the courtyard and the unqualified rule against agency for wrongdoing. Model only the stated contradiction. Qualifying the rule removes this objection without proving the agency account. -/
namespace Talmud.CourtyardAgencyAndTheTheftObjection
open Catalog

def paragraph9 : List String := ["מי", "איכא", "מאן", "דאמר", "חצר", "משום", "שליחות", "איתרבאי", "והתניא", "(שמות", "כב,", "ג)", "בידו", "אין", "לי", "אלא", "ידו", "גגו", "חצירו", "וקרפיפו", "מנין", "ת\"ל", "(שמות", "כב,", "ג)", "המצא", "תמצא", "מכל", "מקום"]
def paragraph10 : List String := ["ואי", "סלקא", "דעתך", "חצר", "משום", "שליחות", "איתרבאי", "אם", "כן", "מצינו", "שליח", "לדבר", "עבירה", "וקיימא", "לן", "אין", "שליח", "לדבר", "עבירה"]

def words : List String := paragraph9 ++ paragraph10
abbrev conflict (included agency noException : Bool) := included && agency && noException

theorem textualCase (a : Bool) :
    ((words.drop 17).take 4 = ["גגו", "חצירו", "וקרפיפו", "מנין"] ∧
     (words.drop 25).take 4 = ["המצא", "תמצא", "מכל", "מקום"] ∧
     (words.drop 36).take 6 = ["אם", "כן", "מצינו", "שליח", "לדבר", "עבירה"]) ∧
    (conflict true a true = true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (u : Bool) :
    ((words.drop 42).take 6 = ["וקיימא", "לן", "אין", "שליח", "לדבר", "עבירה"]) ∧
    (conflict true true u = false ↔ u = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.CourtyardAgencyAndTheTheftObjection
