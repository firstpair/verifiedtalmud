import VerifiedTalmud.Catalog
/-! 168a:1. Consider the stated bar alone in the absence of the exception. Limit the exception to the scholar’s identification of a woman in the aligned explanation. -/
namespace Talmud.AnExceptionToFinalTestimony
open Catalog

def words : List String := ["כיון", "שהגיד", "שוב", "אינו", "חוזר", "ומגיד", "צורבא", "מרבנן", "לאו", "אורחיה", "למידק"]

abbrev barred (alreadyTestified identificationException : Bool) := alreadyTestified && !identificationException

theorem textualCase (t : Bool) :
    ((words.drop 0).take 6 = ["כיון", "שהגיד", "שוב", "אינו", "חוזר", "ומגיד"]) ∧
    (barred t false = t) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    ((words.drop 6).take 5 = ["צורבא", "מרבנן", "לאו", "אורחיה", "למידק"]) ∧
    (barred t false ≠ barred t true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.AnExceptionToFinalTestimony
