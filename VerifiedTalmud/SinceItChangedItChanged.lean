import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 42b:7–8. The flags mark an animal changed in one respect and acceptance of the principle. Since it has changed, it may have changed in another respect; some accept the principle and some do not. Rav Ḥananya bar Avin is linked to rabbi-hanina-b-avin, Abaye bar Avin’s brother, spelled here חנניא. The flags mark a tumtum who betroths a woman and one who is betrothed by a man. Either way the betrothal takes effect out of doubt. -/
namespace Talmud.SinceItChangedItChanged
open Catalog

def paragraph7 : List String := ["אביי", "בר", "אבין", "ורב", "חנניא", "בר", "אבין", "דאמרי", "תרוייהו", "אפי'", "תימא", "רבנן", "הואיל", "ואישתני", "אישתני", "אית", "דאמר", "אישתני", "ואית", "דאמר", "לא", "אישתני"]
def paragraph8 : List String := ["לימא", "אישתני", "ולא", "אישתני", "תנאי", "דתניא", "טומטום", "שקידש", "קדושיו", "קדושין", "נתקדש", "קדושיו", "קדושין"]

def words : List String := paragraph7 ++ paragraph8
abbrev changedThere (changedHere principle : Bool) := changedHere && principle
abbrev betrothalHolds (betrothes isBetrothed : Bool) := betrothes || isBetrothed

def inPassage (p : Person) : Bool :=
  if p = «abaye-b-avin» then decide ((words.drop 0).take 3 = ["אביי", "בר", "אבין"]) else
  if p = «rabbi-hanina-b-avin» then decide ((words.drop 4).take 3 = ["חנניא", "בר", "אבין"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «abaye-b-avin» = true ∧
     inPassage «rabbi-hanina-b-avin» = true ∧
     (words.drop 12).take 3 = ["הואיל", "ואישתני", "אישתני"]) ∧
    (changedThere true true = true ∧ changedThere c false = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «abaye-b-avin» = true ∧
     inPassage «rabbi-hanina-b-avin» = true ∧
     (words.drop 28).take 4 = ["טומטום", "שקידש", "קדושיו", "קדושין"]) ∧
    (betrothalHolds true false = true ∧ betrothalHolds false true = true ∧ betrothalHolds false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SinceItChangedItChanged
