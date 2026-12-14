import VerifiedTalmud.Catalog
/-! 65a:9–10. The flags mark items certainly not from the corpse and doubtful ones. The certain ones are discarded, the doubtful set aside, and the rest combines. The number counts fingerbreadths dug into virgin soil and the flag marks taking the loose earth. One takes the loose earth and digs three fingerbreadths. -/
namespace Talmud.LooseEarthAndThreeFingersOfVirginSoil
open Catalog

def paragraph9 : List String := ["וזורק", "את", "הוודאין", "ומניח", "את", "הספיקות", "והשאר", "מצטרף", "לרוב", "בנינו", "של", "מת", "ולרובע", "עצמות", "למלא", "תרווד", "רקב"]
def paragraph10 : List String := ["הוא", "דאמר", "כי", "האי", "תנא", "דתניא", "וכמה", "שיעור", "תפוסה", "א\"ר", "יוחנן", "משום", "בן", "עזאי", "נוטל", "עפר", "תיחוח", "וחופר", "בבתולה", "שלש", "אצבעות:"]

def words : List String := paragraph9 ++ paragraph10
abbrev combines (certainlyForeign doubtful : Bool) := !certainlyForeign && !doubtful
abbrev surroundingTaken (fingersIntoVirgin : Nat) (looseEarth : Bool) : Bool := looseEarth && 3 ≤ fingersIntoVirgin

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 27).take 2 = ["יוחנן", "משום"]) else
  if p = «shimon-b-azzai» then decide ((words.drop 29).take 2 = ["בן", "עזאי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-b-azzai» = true ∧
     (words.drop 0).take 6 = ["וזורק", "את", "הוודאין", "ומניח", "את", "הספיקות"]) ∧
    (combines true d = false ∧ combines false true = false ∧ combines false false = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «shimon-b-azzai» = true ∧
     (words.drop 34).take 3 = ["וחופר", "בבתולה", "שלש"]) ∧
    (surroundingTaken 3 true = true ∧ surroundingTaken 2 true = false ∧ surroundingTaken 3 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LooseEarthAndThreeFingersOfVirginSoil
