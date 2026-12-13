import VerifiedTalmud.Catalog
/-! 48b:8. At a price of one thousand, exactly the payment of five hundred leaves as much outstanding as has already been paid. Compare the price with the amount paid in this example. If another installment is made without overpayment, the new outstanding balance plus that installment still equals five hundred. -/
namespace Talmud.YehudaAndTheThousandZuzSale
open Catalog

def words : List String := ["ר'", "יהודה", "אומר", "דיו", "שיקנה", "כנגד", "ערבונו", "אמר", "ר'", "שמעון", "בן", "גמליאל", "במה", "דברים", "אמורים", "בזמן", "שאמר", "לו", "ערבוני", "יקון", "אבל", "מכר", "לו", "בית", "או", "שדה", "באלף", "זוז", "ופרע", "לו", "מהם", "חמש", "מאות", "זוז", "קנה", "ומחזיר", "לו", "את", "השאר", "אפילו", "לאחר", "כמה", "שנים", "מאי", "לאו", "הוא", "הדין", "למטלטלין", "בדסתמא", "קני", "להו", "לכולהו"]

def unpaid (price paid : Nat) := price - paid

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 1 = ["יהודה"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 9).take 3 = ["שמעון", "בן", "גמליאל"]) else
  false

theorem textualCase (p : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 26).take 2 = ["באלף", "זוז"] ∧
     (words.drop 28).take 6 = ["ופרע", "לו", "מהם", "חמש", "מאות", "זוז"] ∧
     (words.drop 35).take 4 = ["ומחזיר", "לו", "את", "השאר"]) ∧
    (unpaid 1000 p = p ↔ p = 500) := by
  refine ⟨by decide, ?_⟩
  unfold unpaid
  omega

theorem consequence (k : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 3).take 4 = ["דיו", "שיקנה", "כנגד", "ערבונו"] ∧
     (words.drop 34).take 9 = ["קנה", "ומחזיר", "לו", "את", "השאר", "אפילו", "לאחר", "כמה", "שנים"]) ∧
    (k ≤ 500 → unpaid 1000 (500 + k) + k = 500) := by
  refine ⟨by decide, ?_⟩
  unfold unpaid
  omega

end Talmud.YehudaAndTheThousandZuzSale
