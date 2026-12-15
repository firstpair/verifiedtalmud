import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 7b:12–13. A great man came from our place, yet of everything he said they answered: let the matter be forgotten. The first flag is that Nahum stands alone; the second that great authorities support him. That one may ask for one’s needs in the blessing “Who hears prayer” is followed, since it hangs on great ropes, that is, on great authorities. -/
namespace Talmud.NahumTheMedeOnPersonalRequests
open Catalog

def paragraph12 : List String := ["אמר", "ליה", "רב", "אחא", "בר", "מניומי", "לאביי", "גברא", "רבה", "אתא", "מאתרין", "כל", "מילתא", "דאמר", "אמרי", "ליה", "נשתקע", "הדבר", "ולא", "נאמר", "אמר", "איכא", "חדא", "דעבדינן", "כוותיה", "דתניא", "נחום", "המדי", "אומר", "שואל", "אדם", "צרכיו", "בשומע", "תפלה"]
def paragraph13 : List String := ["אמר", "בר", "מינה", "דההיא", "דתליא", "באשלי", "רברבי"]

def words : List String := paragraph12 ++ paragraph13
abbrev setAside (nahumAlone greatSupport : Bool) := nahumAlone && !greatSupport

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rav-minyomi» then decide ((words.drop 2).take 4 = ["רב", "אחא", "בר", "מניומי"]) else
  if p = «abaye» then decide ((words.drop 6).take 1 = ["לאביי"]) else
  if p = «nahum-hamedi» then decide ((words.drop 26).take 2 = ["נחום", "המדי"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «rav-aha-b-rav-minyomi» = true ∧
     inPassage «abaye» = true ∧
     inPassage «nahum-hamedi» = true ∧
     (words.drop 11).take 9 = ["כל", "מילתא", "דאמר", "אמרי", "ליה", "נשתקע", "הדבר", "ולא", "נאמר"]) ∧
    (setAside n false = n) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence (n : Bool) :
    (inPassage «rav-aha-b-rav-minyomi» = true ∧
     inPassage «abaye» = true ∧
     inPassage «nahum-hamedi» = true ∧
     (words.drop 35).take 6 = ["בר", "מינה", "דההיא", "דתליא", "באשלי", "רברבי"]) ∧
    (setAside n true = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.NahumTheMedeOnPersonalRequests
