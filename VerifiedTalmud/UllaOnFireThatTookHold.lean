import VerifiedTalmud.Catalog
/-! 43a:8–9. The mishna: just as if they ascended they do not descend, so if they descended they do not ascend. The flags mark descent and the fire having taken hold. Ulla says the mishna speaks of parts on which the fire had not taken hold; if it had, they go back up. -/
namespace Talmud.UllaOnFireThatTookHold
open Catalog

def paragraph8 : List String := ["ואלא", "דאם", "ירדו", "יעלו", "הא", "נמי", "תנינא", "כשם", "שאם", "עלו", "לא", "ירדו", "כך", "אם", "ירדו", "לא", "יעלו", "לא", "צריכא", "שמשלה", "בהן", "האור"]
def paragraph9 : List String := ["הא", "נמי", "אמרה", "עולא", "חדא", "זימנא", "דאמר", "עולא", "לא", "שנו", "אלא", "שלא", "משלה", "בהן", "האור", "אבל", "משלה", "בהן", "האור", "יעלו", "מהו", "דתימא", "הני", "מילי"]

def words : List String := paragraph8 ++ paragraph9
abbrev returnsToAltar (descended fireTookHold : Bool) : Bool := !descended || fireTookHold

def inPassage (p : Person) : Bool :=
  if p = «ulla» then decide ((words.drop 25).take 1 = ["עולא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «ulla» = true ∧
     (words.drop 12).take 5 = ["כך", "אם", "ירדו", "לא", "יעלו"]) ∧
    (returnsToAltar true false = false ∧ returnsToAltar false f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    (inPassage «ulla» = true ∧
     (words.drop 37).take 5 = ["אבל", "משלה", "בהן", "האור", "יעלו"]) ∧
    (returnsToAltar true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UllaOnFireThatTookHold
