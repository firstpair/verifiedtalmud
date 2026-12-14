import VerifiedTalmud.Catalog
/-! 49b:5–6. A true flag marks an instrument that can be confused with the single-mouthed drum covered by the decree. A true flag marks the “city of gold”, the crown named in Rabbi Yoḥanan’s explanation. A cap of fine wool is the false case. -/
namespace Talmud.DrumAndBridalCrown
open Catalog

def paragraph5 : List String := ["ועל", "האירוס", "מאי", "אירוס", "א\"ר", "אלעזר", "טבלא", "דחד", "פומא", "רבה", "בר", "רב", "הונא", "עבד", "ליה", "לבריה", "טנבורא", "אתא", "אבוה", "תבריה", "אמר", "ליה", "מיחלף", "בטבלא", "דחד", "פומא", "זיל", "עביד", "ליה", "אפומא", "דחצבא", "או", "אפומא", "דקפיזא"]
def paragraph6 : List String := ["בפולמוס", "של", "טיטוס", "גזרו", "על", "עטרות", "כלות", "וכו'", "מאי", "עטרות", "כלות", "אמר", "רבה", "בר", "בר", "חנה", "אמר", "ר'", "יוחנן", "עיר", "של", "זהב", "תניא", "נמי", "הכי", "איזהו", "עטרות", "כלות", "עיר", "של", "זהב", "אבל", "עושה", "אותה", "כיפה", "של", "מילת"]

def words : List String := paragraph5 ++ paragraph6
abbrev mistaken (resemblesOneMouthedDrum : Bool) := resemblesOneMouthedDrum
abbrev crownAllowed (cityOfGold : Bool) := !cityOfGold

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-rav-huna» then decide ((words.drop 9).take 4 = ["רבה", "בר", "רב", "הונא"]) else
  if p = «titus» then decide ((words.drop 36).take 1 = ["טיטוס"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 46).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 52).take 2 = ["יוחנן", "עיר"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «titus» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 22).take 4 = ["מיחלף", "בטבלא", "דחד", "פומא"]) ∧
    (mistaken r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabbah-b-rav-huna» = true ∧
     inPassage «titus» = true ∧
     inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 65).take 6 = ["אבל", "עושה", "אותה", "כיפה", "של", "מילת"]) ∧
    (crownAllowed g = true ↔ g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.DrumAndBridalCrown
