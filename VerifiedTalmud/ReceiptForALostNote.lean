import VerifiedTalmud.Catalog
/-! 171b:8–9. Rabbi Ilai, linked to the catalog’s amora Rabbi Ila of the Land of Israel. A creditor who lost his note could not collect, and the debtor would eat and rejoice. -/
namespace Talmud.ReceiptForALostNote
open Catalog

def paragraph8 : List String := ["וכן", "כי", "אתא", "רבין", "אמר", "ר'", "אילעא", "כותבין", "שובר"]
def paragraph9 : List String := ["ומסתברא", "דכותבין", "שובר", "דאי", "סלקא", "דעתא", "אין", "כותבין", "שובר", "אבד", "שטרו", "של", "זה", "יאכל", "הלה", "וחדי"]

def words : List String := paragraph8 ++ paragraph9
abbrev reportsOf (p : Person) : Option Person := if p = «ravin» then some «rabbi-ila-jerusalem» else none
abbrev creditorCollects (noteLost receiptWritten : Bool) := !noteLost || receiptWritten

def inPassage (p : Person) : Bool :=
  if p = «ravin» then decide ((words.drop 3).take 2 = ["רבין", "אמר"]) else
  if p = «rabbi-ila-jerusalem» then decide ((words.drop 6).take 1 = ["אילעא"]) else
  false

theorem textualCase  :
    (inPassage «ravin» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 7).take 2 = ["כותבין", "שובר"]) ∧
    (reportsOf «ravin» = some «rabbi-ila-jerusalem») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «ravin» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     (words.drop 18).take 7 = ["אבד", "שטרו", "של", "זה", "יאכל", "הלה", "וחדי"]) ∧
    (creditorCollects true r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ReceiptForALostNote
