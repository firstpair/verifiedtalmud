import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 73b:3–4. The flags mark paying in Tishrei and choosing the wine in Tevet, after the vinegar has been sorted out. They paid for wine only. Whatever turned to vinegar was already vinegar at payment; choosing later only reveals it. The flags mark paying for wine and the jug being wine at payment. -/
namespace Talmud.WineSelectedInTevet
open Catalog

def paragraph3 : List String := ["אמר", "ליה", "רבא", "מברניש", "לרב", "אשי", "חזי", "מר", "רבנן", "דקא", "אכלי", "רביתא", "דיהבי", "זוזי", "אחמרא", "בתשרי", "ומבחרי", "לה", "בטבת"]
def paragraph4 : List String := ["אמר", "ליה", "אינהו", "נמי", "אחמרא", "קא", "יהבי", "אחלא", "לא", "קא", "יהבי", "מעיקרא", "דחמרא", "חמרא", "דחלא", "חלא", "ההיא", "שעתא", "הוא", "דקמבחרי"]

def words : List String := paragraph3 ++ paragraph4
abbrev looksLikeInterest (paidInTishrei selectedInTevet : Bool) := paidInTishrei && selectedInTevet
abbrev receivesWhatWasBought (paidForWine wasWineAtPayment : Bool) := paidForWine && wasWineAtPayment

def inPassage (p : Person) : Bool :=
  if p = «rava-of-barnish» then decide ((words.drop 2).take 2 = ["רבא", "מברניש"]) else
  if p = «rav-ashi» then decide ((words.drop 4).take 2 = ["לרב", "אשי"]) else
  false

theorem textualCase (t v : Bool) :
    (inPassage «rava-of-barnish» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 12).take 7 = ["דיהבי", "זוזי", "אחמרא", "בתשרי", "ומבחרי", "לה", "בטבת"]) ∧
    (looksLikeInterest t v = true ↔ t = true ∧ v = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases v <;> decide

theorem consequence (w : Bool) :
    (inPassage «rava-of-barnish» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 31).take 4 = ["דחמרא", "חמרא", "דחלא", "חלא"]) ∧
    (receivesWhatWasBought true w = true ↔ w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.WineSelectedInTevet
