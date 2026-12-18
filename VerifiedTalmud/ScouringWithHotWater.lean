import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 96b:16–17. The flag says whether scouring is with cold water. The extra rinsing is the lesson. -/
namespace Talmud.ScouringWithHotWater
open Catalog

def paragraph16 : List String := ["רבה", "בר", "עולא", "אמר", "לא", "צריכא", "אלא", "לדאמר", "מר", "מריקה", "ושטיפה", "בצונן", "הא", "אפי'", "בחמין"]
def paragraph17 : List String := ["הניחא", "למ\"ד", "מריקה", "ושטיפה", "בצונן", "אלא", "למ\"ד", "מריקה", "בחמין", "ושטיפה", "בצונן", "מאי", "איכא", "למימר", "שטיפה", "יתירתא:"]

def words : List String := paragraph16 ++ paragraph17
abbrev needed2651 (scourCold : Bool) : Bool := scourCold

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-ulla» then decide ((words.drop 0).take 4 = ["רבה", "בר", "עולא", "אמר"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-bar-ulla» = true ∧
     (words.drop 4).take 11 = ["לא", "צריכא", "אלא", "לדאמר", "מר", "מריקה", "ושטיפה", "בצונן", "הא", "אפי'", "בחמין"]) ∧
    (needed2651 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbah-bar-ulla» = true ∧
     (words.drop 20).take 11 = ["אלא", "למ\"ד", "מריקה", "בחמין", "ושטיפה", "בצונן", "מאי", "איכא", "למימר", "שטיפה", "יתירתא:"]) ∧
    (needed2651 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ScouringWithHotWater
