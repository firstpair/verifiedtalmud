import VerifiedTalmud.Catalog
/-! 51a:8. The alternatives in this comparison are brothers and a teacher with a student. The extension to brothers was prompted by the case of a sister’s husband. The exception for necessary assistance operates independently of the local rule concerning brothers. -/
namespace Talmud.LocalPracticeAndTheTeachersNeed
open Catalog

def words : List String := ["ואתו", "אינהו", "וגזור", "בשני", "אחין", "משום", "בעל", "אחותו", "תנא", "תלמיד", "לא", "ירחץ", "עם", "רבו", "ואם", "רבו", "צריך", "לו", "מותר"]

abbrev restricted780 (teacher assistance kabul : Bool) := if teacher then !assistance else kabul

theorem textualCase (t a : Bool) :
    ((words.drop 0).take 8 = ["ואתו", "אינהו", "וגזור", "בשני", "אחין", "משום", "בעל", "אחותו"]) ∧
    (restricted780 t a true ≠ restricted780 t a false ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases a <;> decide

theorem consequence (a k : Bool) :
    ((words.drop 8).take 11 = ["תנא", "תלמיד", "לא", "ירחץ", "עם", "רבו", "ואם", "רבו", "צריך", "לו", "מותר"]) ∧
    (restricted780 true a k = false ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases k <;> decide

end Talmud.LocalPracticeAndTheTeachersNeed
