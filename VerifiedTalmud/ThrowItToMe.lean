import VerifiedTalmud.Catalog
/-! 9a:3–4. A true flag means her reply was only "just throw it". True means she is betrothed. Ravina says she is; Rav Sama bar Rakta, who has no catalog entry, says she is not, and the ruling follows him. Ravina is not linked because there are two of that name. -/
namespace Talmud.ThrowItToMe
open Catalog

def paragraph3 : List String := ["ההוא", "גברא", "דהוה", "קא", "שדי", "תמרי", "מדקלא", "אתאי", "ההיא", "איתתא", "א\"ל", "שדי", "לי", "תרתי", "אמר", "לה", "אי", "שדינא", "ליך", "מיקדשת", "לי", "אמרה", "ליה", "שדי", "מישדא", "אמר", "רב", "זביד", "כל", "שדי", "מישדא", "לאו", "כלום", "הוא"]
def paragraph4 : List String := ["איבעיא", "להו", "הב", "אשקי", "ושדי", "מהו", "אמר", "רבינא", "מקודשת", "רב", "סמא", "בר", "רקתא", "אמר", "תגא", "דמלכא", "אינה", "מקודשת", "והלכתא", "אינה", "מקודשת"]

def words : List String := paragraph3 ++ paragraph4
abbrev betrothed (merelyAsked : Bool) := !merelyAsked
abbrev differ (first second : Bool) := first != second

def inPassage (p : Person) : Bool :=
  if p = «rav-zevid» then decide ((words.drop 27).take 1 = ["זביד"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-zevid» = true ∧
     (words.drop 28).take 6 = ["כל", "שדי", "מישדא", "לאו", "כלום", "הוא"]) ∧
    (betrothed m = true ↔ m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rav-zevid» = true ∧
     (words.drop 40).take 3 = ["אמר", "רבינא", "מקודשת"]) ∧
    (differ a b = true ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ThrowItToMe
