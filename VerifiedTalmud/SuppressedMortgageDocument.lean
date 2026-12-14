import VerifiedTalmud.Catalog
/-! 110a:6–7. Let l and b be the terms claimed by the lender and the borrower. Rav Yehuda believes the lender because he could have claimed a purchase. They answer that a document kept for collection is guarded, so a claim to have lost it suggests suppression. -/
namespace Talmud.SuppressedMortgageDocument
open Catalog

def paragraph6 : List String := ["מלוה", "אומר", "חמש", "לוה", "אומר", "שלש", "א\"ל", "אייתי", "לי", "שטרך", "א\"ל", "שטרא", "אירכס", "לי", "אמר", "רב", "יהודה", "מלוה", "נאמן", "מגו", "דאי", "בעי", "אמר", "לקוחה", "היא", "בידי"]
def paragraph7 : List String := ["א\"ל", "רב", "פפא", "לרב", "אשי", "רב", "זביד", "ורב", "עוירא", "לא", "סבירא", "להו", "הא", "דרב", "יהודה", "מאי", "טעמא", "האי", "שטרא", "כיון", "דלגוביינא", "קאי", "מיזהר", "זהיר", "ביה", "ומיכבש", "הוא", "דכבשיה", "לשטריה", "סבר", "אוכלה", "תרתין", "שנין", "יתירתא"]

def words : List String := paragraph6 ++ paragraph7
abbrev lenderBelieved (couldClaimPurchase documentKeptCarefully : Bool) := couldClaimPurchase && !documentKeptCarefully

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 14).take 4 = ["אמר", "רב", "יהודה", "מלוה"]) else
  if p = «rav-pappa» then decide ((words.drop 27).take 2 = ["רב", "פפא"]) else
  if p = «rav-ashi» then decide ((words.drop 29).take 2 = ["לרב", "אשי"]) else
  if p = «rav-zevid» then decide ((words.drop 31).take 2 = ["רב", "זביד"]) else
  if p = «rav-avira» then decide ((words.drop 33).take 2 = ["ורב", "עוירא"]) else
  false

theorem textualCase (l b : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-zevid» = true ∧
     inPassage «rav-avira» = true ∧
     (words.drop 0).take 6 = ["מלוה", "אומר", "חמש", "לוה", "אומר", "שלש"]) ∧
    (l = 5 → b = 3 → l - b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (k : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-zevid» = true ∧
     inPassage «rav-avira» = true ∧
     (words.drop 45).take 6 = ["כיון", "דלגוביינא", "קאי", "מיזהר", "זהיר", "ביה"]) ∧
    (lenderBelieved true k = true ↔ k = false) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.SuppressedMortgageDocument
