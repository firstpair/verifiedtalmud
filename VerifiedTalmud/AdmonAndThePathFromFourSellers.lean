import VerifiedTalmud.Catalog
/-! 37b:24–25. Rava: four buyers from four sellers, or four from one, can all refuse; the dispute is one buyer from four sellers. The numbers are buyers and sellers. The flag says the buyer acquired from four sellers. Admon holds the owner can say his path is with that buyer in any case; the Rabbis disagree. -/
namespace Talmud.AdmonAndThePathFromFourSellers
open Catalog

def paragraph24 : List String := ["א\"ה", "מ\"ט", "דאדמון", "ואמר", "רבא", "בארבעה", "דאתו", "מכח", "ארבעה", "וארבעה", "דאתו", "מכח", "חד", "כולי", "עלמא", "לא", "פליגי", "דמצו", "מדחי", "ליה"]
def paragraph25 : List String := ["כי", "פליגי", "בחד", "דאתי", "מכח", "ארבעה", "אדמון", "סבר", "מצי", "א\"ל", "מכל", "מקום", "דרכי", "גבך", "הוא", "ורבנן", "סברי", "דא\"ל", "אי", "שתקת", "שתקת", "ואי", "לא", "מהדרנא", "שטרא", "למרייהו", "ולא", "מצית", "לאשתעויי", "דינא", "בהדייהו"]

def words : List String := paragraph24 ++ paragraph25
abbrev disputed (buyers sellers : Nat) : Bool := decide (buyers = 1 ∧ sellers = 4)
abbrev pathOwed (p : Person) (oneFromFour : Bool) : Bool := decide (p = «admon») && oneFromFour

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 4).take 1 = ["רבא"]) else
  if p = «admon» then decide ((words.drop 26).take 1 = ["אדמון"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     inPassage «admon» = true ∧
     (words.drop 5).take 12 = ["בארבעה", "דאתו", "מכח", "ארבעה", "וארבעה", "דאתו", "מכח", "חד", "כולי", "עלמא", "לא", "פליגי"]) ∧
    (disputed 4 4 = false ∧ disputed 4 1 = false ∧ disputed 1 4 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    (inPassage «rava» = true ∧
     inPassage «admon» = true ∧
     (words.drop 26).take 3 = ["אדמון", "סבר", "מצי"]) ∧
    (pathOwed «admon» b = b ∧ pathOwed «rava» b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.AdmonAndThePathFromFourSellers
