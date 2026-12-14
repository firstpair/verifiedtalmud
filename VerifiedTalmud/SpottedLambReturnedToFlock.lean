import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 118b:4. The flags mark returning the lamb to the owner’s flock and the lamb being spotted. Read with Rav Ḥanan bar Abba’s qualification, the thief is exempt only when both hold. Rav concedes only for a spotted lamb, whose return the owner notices; an unspotted lamb returned to the flock does not free the thief. -/
namespace Talmud.SpottedLambReturnedToFlock
open Catalog

def words : List String := ["ומי", "אמר", "רב", "הכי", "והאמר", "רב", "החזירו", "לעדר", "שבמדבר", "יצא", "אמר", "רב", "חנן", "בר", "אבא", "מודה", "רב", "ברקועתא"]

abbrev exempt (returnedToFlock spotted : Bool) : Bool := returnedToFlock && spotted

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 4).take 3 = ["והאמר", "רב", "החזירו"]) else
  if p = «rav-hanan-b-abba» then decide ((words.drop 12).take 4 = ["חנן", "בר", "אבא", "מודה"]) else
  false

theorem textualCase (r s : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-hanan-b-abba» = true ∧
     (words.drop 6).take 4 = ["החזירו", "לעדר", "שבמדבר", "יצא"]) ∧
    (exempt r s = true ↔ r = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

theorem consequence (r : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-hanan-b-abba» = true ∧
     (words.drop 15).take 3 = ["מודה", "רב", "ברקועתא"]) ∧
    (exempt r false = false ∧ exempt true true = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.SpottedLambReturnedToFlock
