import VerifiedTalmud.Catalog
/-! 171b:10. The flags record payment and loss of the receipt, the risk Abaye raises. Rava accepts the consequence with the verse that the borrower is servant to the lender. -/
namespace Talmud.LostReceiptRisk
open Catalog

def words : List String := ["מתקיף", "לה", "אביי", "ואלא", "מאי", "כותבין", "שובר", "אבד", "שוברו", "של", "זה", "יאכל", "הלה", "וחדי", "א\"ל", "רבא", "אין", "עבד", "לוה", "לאיש", "מלוה"]

abbrev paysTwice (paid receiptLost : Bool) := paid && receiptLost

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 2).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 15).take 1 = ["רבא"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 7).take 7 = ["אבד", "שוברו", "של", "זה", "יאכל", "הלה", "וחדי"]) ∧
    (paysTwice true l = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (p l : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 17).take 4 = ["עבד", "לוה", "לאיש", "מלוה"]) ∧
    (paysTwice p l = true ↔ p = true ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases l <;> decide

end Talmud.LostReceiptRisk
