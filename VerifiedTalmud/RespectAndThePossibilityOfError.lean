import VerifiedTalmud.Catalog
/-! 85b:1. Compare the stated priority for rinsing with a risk-only objection. Respect marks avoiding the indignity of leaving sacred material like carrion. The comparison is local to this exchange. Test whether both evaluations favor rinsing without treating preference as a denial of possible error. -/
namespace Talmud.RespectAndThePossibilityOfError
open Catalog

def words : List String := ["ואנן", "ניקו", "נעביד", "להו", "לכהנים", "מילתא", "דאתו", "בה", "לידי", "תקלה", "אפ\"ה", "עדיפא", "שלא", "יהו", "קדשי", "שמים", "מוטלים", "כנבילה"]

abbrev prefer2106 (respect risk : Bool) := respect || !risk

theorem textualCase (d r : Bool) :
    ((words.drop 5).take 5 = ["מילתא", "דאתו", "בה", "לידי", "תקלה"] ∧
     (words.drop 10).take 8 = ["אפ\"ה", "עדיפא", "שלא", "יהו", "קדשי", "שמים", "מוטלים", "כנבילה"]) ∧
    (prefer2106 d r ≠ (!r) ↔ d = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases r <;> decide

theorem consequence (d : Bool) :
    ((words.drop 10).take 8 = ["אפ\"ה", "עדיפא", "שלא", "יהו", "קדשי", "שמים", "מוטלים", "כנבילה"]) ∧
    ((∀ r, prefer2106 d r = true) ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.RespectAndThePossibilityOfError
