import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 66b:15–16. The second flag is whether the pledged thing stands to be sold, as wine does and land does not. On that rule no conditional “if” pledge acquires, whatever the object. -/
namespace Talmud.WineStandsForSale
open Catalog

def paragraph15 : List String := ["רב", "בר", "שבא", "הוה", "מסיק", "ביה", "רב", "כהנא", "זוזי", "א\"ל", "אי", "לא", "פרענא", "לך", "ליום", "פלוני", "גבי", "מהאי", "חמרא", "סבר", "רב", "פפא", "למימר", "כי", "אמרינן", "אסמכתא", "לא", "קניא", "הני", "מילי", "בארעא", "דלאו", "לזבוני", "קיימא", "אבל", "חמרא", "כיון", "דלזבוני", "קאי", "כזוזי", "דמי"]
def paragraph16 : List String := ["א\"ל", "רב", "הונא", "בריה", "דרב", "יהושע", "לרב", "פפא", "הכי", "אמרי'", "משמיה", "דרבה", "כל", "דאי", "לא", "קני"]

def words : List String := paragraph15 ++ paragraph16
abbrev pledgeBinds (pappaReasoning forSale : Bool) := pappaReasoning && forSale

def inPassage (p : Person) : Bool :=
  if p = «rav-bar-sheva» then decide ((words.drop 0).take 3 = ["רב", "בר", "שבא"]) else
  if p = «rav-pappa» then decide ((words.drop 20).take 2 = ["רב", "פפא"]) else
  if p = «rav-huna-b-r-yehoshua» then decide ((words.drop 43).take 4 = ["הונא", "בריה", "דרב", "יהושע"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-bar-sheva» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 34).take 7 = ["אבל", "חמרא", "כיון", "דלזבוני", "קאי", "כזוזי", "דמי"]) ∧
    (pledgeBinds true s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-bar-sheva» = true ∧
     inPassage «rav-pappa» = true ∧
     inPassage «rav-huna-b-r-yehoshua» = true ∧
     (words.drop 53).take 4 = ["כל", "דאי", "לא", "קני"]) ∧
    (pledgeBinds false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.WineStandsForSale
