import VerifiedTalmud.Catalog
/-! 7b:13. Interpret the procedure after admission as tearing the instrument. On that emendation it supplies no example of relying on a receipt while an instrument exists. Rava keeps the receipt in a locality with no written contract. Evidence for the proposed generalization would require both a literal receipt and an existing instrument. -/
namespace Talmud.ReceiptWhereNoContractIsWritten
open Catalog

def words : List String := ["אם", "אמרה", "טמאה", "אני", "וכו'", "שמעת", "מינה", "כותבין", "שובר"]

def context7bp14 : List String := ["אמר", "אביי", "תני", "מקרעת", "א\"ל", "רבא", "והא", "שוברת", "קתני", "אלא", "אמר", "רבא", "במקום", "שאין", "כותבין", "כתובה", "עסקינן"]
def impliesGeneralReceipt (literal hasDocument : Bool) := literal && hasDocument
def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((context7bp14.drop 0).take 2 = ["אמר", "אביי"]) else
  if p = «rava» then decide ((context7bp14.drop 9).take 3 = ["אלא", "אמר", "רבא"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 5 = ["אם", "אמרה", "טמאה", "אני", "וכו'"]) ∧
    (((context7bp14.drop 2).take 2 = ["תני", "מקרעת"] ∧ (context7bp14.drop 12).take 5 = ["במקום", "שאין", "כותבין", "כתובה", "עסקינן"]) ∧ (impliesGeneralReceipt false true = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (literal doc : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 5).take 4 = ["שמעת", "מינה", "כותבין", "שובר"]) ∧
    (((context7bp14.drop 2).take 2 = ["תני", "מקרעת"] ∧ (context7bp14.drop 12).take 5 = ["במקום", "שאין", "כותבין", "כתובה", "עסקינן"]) ∧ (impliesGeneralReceipt literal doc = true ↔ literal = true ∧ doc = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases literal <;> cases doc <;> decide

end Talmud.ReceiptWhereNoContractIsWritten
