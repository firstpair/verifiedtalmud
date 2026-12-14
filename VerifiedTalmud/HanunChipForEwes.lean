import VerifiedTalmud.Catalog
/-! 54b:13–14. The chip makes the ewe sneeze so the worms fall from its head. Rams butt one another and the worms fall by themselves. For Rav Huna the word comes from the name of the tree. For the others it means something done out of compassion. -/
namespace Talmud.HanunChipForEwes
open Catalog

def paragraph13 : List String := ["אלא", "א\"ר", "הונא", "עץ", "אחד", "יש", "בכרכי", "הים", "וחנון", "שמו", "ומביאין", "קיסם", "ומניחין", "לה", "בחוטמה", "כדי", "שתתעטש", "ויפלו", "דרני", "ראשה", "אי", "הכי", "זכרים", "נמי", "כיון", "דמנגחי", "זכרים", "בהדדי", "ממילא", "נפלן", "שמעון", "נזירא", "אמר", "קיסמא", "דריתמא"]
def paragraph14 : List String := ["בשלמא", "דרב", "הונא", "היינו", "דקתני", "חנונות", "אלא", "לרבנן", "מאי", "חנונות", "דעבדינן", "להו", "מילתא", "דמרחמינן", "עלייהו:"]

def words : List String := paragraph13 ++ paragraph14
abbrev needsChip (hasWorms butts : Bool) := hasWorms && !butts
abbrev nameExplained (fromTree fromMercy : Bool) := fromTree || fromMercy

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 2).take 3 = ["הונא", "עץ", "אחד"]) else
  if p = «simeon-b-the-nazir» then decide ((words.drop 30).take 2 = ["שמעון", "נזירא"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «simeon-b-the-nazir» = true ∧
     (words.drop 24).take 6 = ["כיון", "דמנגחי", "זכרים", "בהדדי", "ממילא", "נפלן"]) ∧
    (needsChip true b = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav-huna» = true ∧
     inPassage «simeon-b-the-nazir» = true ∧
     (words.drop 45).take 4 = ["דעבדינן", "להו", "מילתא", "דמרחמינן"]) ∧
    (nameExplained false m = true ↔ m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.HanunChipForEwes
