import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 90b:6–7. The first flag marks money left in the collection boxes, the second the priests’ court still sitting. The court does not rise until the money is spent, so the offerings bought with it are brought. By Torah law he is fit, and only the Sages’ decree excludes him; without the decree the lamb would be slaughtered for him. -/
namespace Talmud.CollectionBoxesAndTheCreepingAnimal
open Catalog

def paragraph6 : List String := ["וכדרב", "שמעיה", "דאמר", "חזקה", "אין", "ב\"ד", "של", "כהנים", "עומדין", "משם", "עד", "שיכלו", "מעות", "שבשופרות"]
def paragraph7 : List String := ["ולרב", "מדאורייתא", "מיחזא", "חזי", "ורבנן", "הוא", "דגזרו", "ביה", "אלמה", "אמר", "רב", "מטמאין", "אחד", "מהן", "בשרץ"]

def words : List String := paragraph6 ++ paragraph7
abbrev offeringsBrought (moneyInBoxes courtSits : Bool) : Bool := !moneyInBoxes || courtSits
abbrev slaughterFor (torahFit rabbinicDecree : Bool) : Bool := torahFit && !rabbinicDecree

def inPassage (p : Person) : Bool :=
  if p = «rav-shemaya» then decide ((words.drop 0).take 2 = ["וכדרב", "שמעיה"]) else
  if p = «rav» then decide ((words.drop 23).take 2 = ["אמר", "רב"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rav-shemaya» = true ∧
     inPassage «rav» = true ∧
     (words.drop 10).take 4 = ["עד", "שיכלו", "מעות", "שבשופרות"]) ∧
    (offeringsBrought m true = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «rav-shemaya» = true ∧
     inPassage «rav» = true ∧
     (words.drop 15).take 7 = ["מדאורייתא", "מיחזא", "חזי", "ורבנן", "הוא", "דגזרו", "ביה"]) ∧
    (slaughterFor true true = false ∧ slaughterFor true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CollectionBoxesAndTheCreepingAnimal
