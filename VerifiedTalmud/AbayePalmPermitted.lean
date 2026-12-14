import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 100a:6–7. The flags mark a height of less than three handbreadths near the roof and the view of Rabba. Rav Yosef permitted it to Abaye. Rabba permits roots within three handbreadths of the ground and Rav Sheshet forbids them. -/
namespace Talmud.AbayePalmPermitted
open Catalog

def paragraph6 : List String := ["ההוא", "דיקלא", "דהוה", "לאביי", "והוה", "סליק", "באיפומא", "אתא", "לקמיה", "דרב", "יוסף", "ושרא", "ליה"]
def paragraph7 : List String := ["אמר", "רב", "אחא", "בר", "תחליפא", "דשרא", "לך", "כרבה", "שרא", "לך"]

def words : List String := paragraph6 ++ paragraph7
abbrev mayUse (belowThree rabbaView : Bool) := belowThree && rabbaView
abbrev basis (permitted : Bool) : Option Person := if permitted then some «rabbah-b-nachmani» else none

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 2).take 2 = ["דהוה", "לאביי"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 9).take 2 = ["דרב", "יוסף"]) else
  if p = «rav-aha-b-tahlifa» then decide ((words.drop 15).take 3 = ["אחא", "בר", "תחליפא"]) else
  if p = «rabbah-b-nachmani» then decide ((words.drop 20).take 2 = ["כרבה", "שרא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-aha-b-tahlifa» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 11).take 2 = ["ושרא", "ליה"]) ∧
    (mayUse b true = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-aha-b-tahlifa» = true ∧
     inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 18).take 5 = ["דשרא", "לך", "כרבה", "שרא", "לך"]) ∧
    (basis true = some «rabbah-b-nachmani») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbayePalmPermitted
