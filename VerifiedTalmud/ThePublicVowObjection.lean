import VerifiedTalmud.Catalog
/-! 36a:1. Assume ordinary annulment is available in private. Vary only the legal position on public vows. The objection permits annulment even in public. The stronger arrangement discussed next is outside this test. -/
namespace Talmud.ThePublicVowObjection
open Catalog

def words : List String := ["דמדרינן", "ליה", "ברבים", "הניחא", "למאן", "דאמר", "נדר", "שהודר", "ברבים", "אין", "לו", "הפרה", "אלא", "למאן", "דאמר", "יש", "לו", "הפרה", "מאי", "איכא", "למימר"]

abbrev canUndo1571 (isPublic publicAnnulment : Bool) := !isPublic || publicAnnulment

theorem textualCase (p a : Bool) :
    ((words.drop 0).take 12 = ["דמדרינן", "ליה", "ברבים", "הניחא", "למאן", "דאמר", "נדר", "שהודר", "ברבים", "אין", "לו", "הפרה"]) ∧
    (canUndo1571 p a = false ↔ p = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases a <;> decide

theorem consequence (p : Bool) :
    ((words.drop 12).take 9 = ["אלא", "למאן", "דאמר", "יש", "לו", "הפרה", "מאי", "איכא", "למימר"]) ∧
    (canUndo1571 p true = canUndo1571 false true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ThePublicVowObjection
