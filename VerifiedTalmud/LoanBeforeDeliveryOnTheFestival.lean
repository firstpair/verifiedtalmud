import VerifiedTalmud.Catalog
/-! 38a:6. Here the borrowing was arranged before the Festival. Each flag indicates an event before the Festival began. The ruling assigns the borrower’s boundary even in the disputed case. Only prior agreements are compared. -/
namespace Talmud.LoanBeforeDeliveryOnTheFestival
open Catalog

def words : List String := ["השואל", "כלי", "מחבירו", "מערב", "יו\"ט:", "פשיטא", "לא", "צריכא", "שלא", "מסרו", "לו", "אלא", "ביו\"ט", "מהו", "דתימא", "לאו", "ברשותיה", "אוקמיה", "קמ\"ל"]

abbrev borrower161 (agreement delivery : Bool) := agreement || delivery

theorem textualCase  :
    ((words.drop 8).take 5 = ["שלא", "מסרו", "לו", "אלא", "ביו\"ט"]) ∧
    (borrower161 true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Bool) :
    ((words.drop 13).take 6 = ["מהו", "דתימא", "לאו", "ברשותיה", "אוקמיה", "קמ\"ל"]) ∧
    (borrower161 true d ≠ d ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.LoanBeforeDeliveryOnTheFestival
