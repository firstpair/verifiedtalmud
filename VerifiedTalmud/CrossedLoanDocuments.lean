import VerifiedTalmud.Catalog
/-! 110a:4–5. A true flag marks a creditor who later borrowed from his own debtor. Rav Sheshet asks why sacks should be exchanged. Rav Naḥman has each collect. Let x and y be the two debts. -/
namespace Talmud.CrossedLoanDocuments
open Catalog

def paragraph4 : List String := ["מתני׳", "שנים", "שהוציאו", "שטר", "חוב", "זה", "על", "זה", "אדמון", "אומר", "אילו", "הייתי", "חייב", "לך", "כיצד", "אתה", "לוה", "ממני", "וחכ\"א", "זה", "גובה", "שטר", "חובו", "וזה", "גובה", "שטר", "חובו:"]
def paragraph5 : List String := ["גמ׳", "אתמר", "שנים", "שהוציאו", "שטר", "חוב", "זה", "על", "זה", "רב", "נחמן", "אמר", "זה", "גובה", "וזה", "גובה", "רב", "ששת", "אמר", "הפוכי", "מטרתא", "למה", "לי", "אלא", "זה", "עומד", "בשלו", "וזה", "עומד", "בשלו"]

def words : List String := paragraph4 ++ paragraph5
abbrev claimStands (creditorLaterBorrowed : Bool) := !creditorLaterBorrowed

def inPassage (p : Person) : Bool :=
  if p = «admon» then decide ((words.drop 8).take 1 = ["אדמון"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 36).take 3 = ["רב", "נחמן", "אמר"]) else
  if p = «rav-sheshet» then decide ((words.drop 43).take 3 = ["רב", "ששת", "אמר"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «admon» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 10).take 8 = ["אילו", "הייתי", "חייב", "לך", "כיצד", "אתה", "לוה", "ממני"]) ∧
    (claimStands b = false ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (x y : Nat) :
    (inPassage «admon» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 46).take 4 = ["הפוכי", "מטרתא", "למה", "לי"]) ∧
    (x = y → x - y = 0 ∧ y - x = 0) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.CrossedLoanDocuments
