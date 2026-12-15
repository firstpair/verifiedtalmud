import VerifiedTalmud.Catalog
/-! 168a:4–5. By the verse “he shall write and give” the husband pays; nowadays the Sages placed the fee on the woman so that he will not delay. The first flag marks the present practice, the second the risk of delay; without the present practice the wife never pays. A document may be written for the borrower even when the lender is not with him; the Gemara says this is needed for a business venture. The first flag marks the borrower’s presence, the second the lender’s, which is not required. -/
namespace Talmud.ScribesFeeAndTheBorrowersDocument
open Catalog

def paragraph4 : List String := ["והבעל", "נותן", "שכר", "וכו':", "מאי", "טעמא", "דאמר", "קרא", "(דברים", "כד,", "א)", "וכתב", "ונתן", "והאידנא", "דלא", "עבדינן", "הכי", "שדיוהו", "רבנן", "אאשה", "כי", "היכי", "דלא", "לשהייה:"]
def paragraph5 : List String := ["כותבין", "שטר", "ללוה", "אף", "על", "פי", "שאין", "מלוה", "עמו", "וכו':", "פשיטא", "לא", "צריכא", "בעיסקא:"]

def words : List String := paragraph4 ++ paragraph5
abbrev wifePays (nowadays delayRisk : Bool) : Bool := nowadays && delayRisk
abbrev mayWrite (borrowerPresent lenderPresent : Bool) : Bool := borrowerPresent

theorem textualCase (d : Bool) :
    ((words.drop 17).take 7 = ["שדיוהו", "רבנן", "אאשה", "כי", "היכי", "דלא", "לשהייה:"]) ∧
    (wifePays false d = false ∧ wifePays true true = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (l : Bool) :
    ((words.drop 34).take 4 = ["פשיטא", "לא", "צריכא", "בעיסקא:"]) ∧
    (mayWrite true l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.ScribesFeeAndTheBorrowersDocument
