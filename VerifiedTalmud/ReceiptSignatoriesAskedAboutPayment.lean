import VerifiedTalmud.Catalog
/-! 20b:26. On the initial reading authentication of signatures suffices. The proposed rereading demands confirmation of repayment from those who signed. The first asks about handwriting and the second about payment, as explained at 21a:1. The answers can differ exactly when the two facts differ. -/
namespace Talmud.ReceiptSignatoriesAskedAboutPayment
open Catalog

def words : List String := ["ת\"ש", "סמפון", "שיש", "עליו", "עדים", "יתקיים", "בחותמיו", "אימא", "יתקיים", "מחותמיו"]

def context21ap1 : List String := ["דשיילינן", "להו", "לסהדי", "אי", "פרוע", "אי", "לא", "פרוע"]
def validates (askPayment signatures confirmPayment : Bool) :=
  if askPayment then confirmPayment else signatures

theorem textualCase  :
    ((words.drop 1).take 6 = ["סמפון", "שיש", "עליו", "עדים", "יתקיים", "בחותמיו"]) ∧
    ((context21ap1.drop 0).take 8 = ["דשיילינן", "להו", "לסהדי", "אי", "פרוע", "אי", "לא", "פרוע"] ∧ (validates false true false = true ∧ validates true true false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s p : Bool) :
    ((words.drop 7).take 3 = ["אימא", "יתקיים", "מחותמיו"]) ∧
    ((context21ap1.drop 0).take 8 = ["דשיילינן", "להו", "לסהדי", "אי", "פרוע", "אי", "לא", "פרוע"] ∧ (validates true s p ≠ validates false s p ↔ s ≠ p)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases s <;> cases p <;> decide

end Talmud.ReceiptSignatoriesAskedAboutPayment
