import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 111a:12–13. The first flag marks liver or udder placed under the meat, the second a case after the fact. Under the meat, the meat is permitted outright. On top of the meat it is permitted only after the fact. Rav Ashi came to the house of his father-in-law Rami bar Abba. -/
namespace Talmud.LiverUnderTheMeat
open Catalog

def paragraph12 : List String := ["דרש", "מרימר", "הלכתא", "בין", "כבדא", "בין", "כחלא", "תותי", "בשרא", "שרי", "עילוי", "בשרא", "דיעבד", "אין", "לכתחלה", "לא"]
def paragraph13 : List String := ["רב", "אשי", "איקלע", "לבי", "רמי", "בר", "אבא", "חמוה", "חזייה", "לבריה", "דרמי", "בר", "אבא", "דקא"]

def words : List String := paragraph12 ++ paragraph13
abbrev meatPermitted (underMeat afterTheFact : Bool) : Bool := underMeat || afterTheFact
abbrev visited (guest host : Person) : Bool := decide (guest = «rav-ashi») && decide (host = «rami-b-abba»)

def inPassage (p : Person) : Bool :=
  if p = «mareimar» then decide ((words.drop 0).take 2 = ["דרש", "מרימר"]) else
  if p = «rav-ashi» then decide ((words.drop 16).take 2 = ["רב", "אשי"]) else
  if p = «rami-b-abba» then decide ((words.drop 20).take 3 = ["רמי", "בר", "אבא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «mareimar» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rami-b-abba» = true ∧
     (words.drop 7).take 3 = ["תותי", "בשרא", "שרי"]) ∧
    (meatPermitted true a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «mareimar» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rami-b-abba» = true ∧
     (words.drop 16).take 7 = ["רב", "אשי", "איקלע", "לבי", "רמי", "בר", "אבא"]) ∧
    (meatPermitted false true = true ∧ meatPermitted false false = false ∧ visited «rav-ashi» «rami-b-abba» = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LiverUnderTheMeat
