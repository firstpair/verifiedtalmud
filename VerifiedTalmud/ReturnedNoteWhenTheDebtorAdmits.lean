import VerifiedTalmud.Catalog
/-! 17a:18–19. The first flag marks a debtor who admits the debt, the second a concern that the note is being kept for reuse. When the debtor admits and there is no such concern the note goes back. Plain Rav Kahana is left unnamed by the project’s convention. The lender would not leave a repaid note to be reused against him, so the concern is dismissed; were the concern real, the note would not be returned even when the debtor admits. -/
namespace Talmud.ReturnedNoteWhenTheDebtorAdmits
open Catalog

def paragraph18 : List String := ["רב", "כהנא", "אמר", "כשחייב", "מודה", "אי", "הכי", "מאי", "למימרא"]
def paragraph19 : List String := ["מהו", "דתימא", "האי", "מפרע", "פרעיה", "והאי", "דקא", "אמר", "לא", "פרעתיה", "משום", "דקבעי", "מהדר", "למזפא", "ביה", "זמנא", "אחריתי", "ולפשיטי", "דספרא", "חייש", "קמ\"ל", "דאם", "כן", "מלוה", "גופיה", "לא", "שבק", "סבר", "שמעי", "בי", "רבנן", "ומפסדי", "לי"]

def words : List String := paragraph18 ++ paragraph19
abbrev returnNote (debtorAdmits fearReuse : Bool) : Bool := debtorAdmits && !fearReuse

theorem textualCase  :
    ((words.drop 3).take 6 = ["כשחייב", "מודה", "אי", "הכי", "מאי", "למימרא"]) ∧
    (returnNote true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    ((words.drop 30).take 6 = ["דאם", "כן", "מלוה", "גופיה", "לא", "שבק"]) ∧
    (returnNote true false = true ∧ returnNote a true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ReturnedNoteWhenTheDebtorAdmits
