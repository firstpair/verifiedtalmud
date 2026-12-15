import VerifiedTalmud.Catalog
/-! 139b:2–3. The flags mark that the wife sold her usufruct property in her husband’s lifetime and that she died married to him. Then the husband takes it back from the buyers. The flags mark that the case is the Jubilee and that treating him as a buyer would cause him loss. There the Sages treat him as an heir; elsewhere as a buyer, whichever is better for him. -/
namespace Talmud.HusbandAsHeirAndAsPurchaser
open Catalog

def paragraph2 : List String := ["אמר", "ליה", "רבא", "והשתא", "דשלח", "מי", "ידעינן", "האמר", "ר'", "יוסי", "בר'", "חנינא", "באושא", "התקינו", "האשה", "שמכרה", "נכסי", "מלוג", "בחיי", "בעלה", "ומתה", "הבעל", "מוציא", "מיד", "הלקוחות"]
def paragraph3 : List String := ["אלא", "אמר", "רב", "אשי", "בעל", "שויוהו", "רבנן", "כיורש", "ושויוהו", "רבנן", "כלוקח", "והיכא", "דטבא", "ליה", "עבדו", "ליה", "גבי", "יובל", "שויוהו", "רבנן", "כיורש", "משום", "פסידא", "דידיה", "גבי", "דר'", "יוסי", "בר'", "חנינא", "שויוהו", "רבנן", "כלוקח", "משום", "פסידא", "דידיה", "גבי", "דרבין", "משום", "פסידא", "דאלמנה", "שויוהו", "רבנן", "כיורש"]

def words : List String := paragraph2 ++ paragraph3
abbrev husbandReclaims (wifeSoldMelog diedMarried : Bool) : Bool := wifeSoldMelog && diedMarried
abbrev treatedAsHeir (jubileeCase lossToHim : Bool) : Bool := jubileeCase && lossToHim

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["רבא"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 9).take 3 = ["יוסי", "בר'", "חנינא"]) else
  if p = «rav-ashi» then decide ((words.drop 27).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (s d : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 21).take 4 = ["הבעל", "מוציא", "מיד", "הלקוחות"]) ∧
    (husbandReclaims s d = true ↔ s = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases d <;> decide

theorem consequence (j l : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 29).take 7 = ["בעל", "שויוהו", "רבנן", "כיורש", "ושויוהו", "רבנן", "כלוקח"]) ∧
    (treatedAsHeir j l = true ↔ j = true ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases j <;> cases l <;> decide

end Talmud.HusbandAsHeirAndAsPurchaser
