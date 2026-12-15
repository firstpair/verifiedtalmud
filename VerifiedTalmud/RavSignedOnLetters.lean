import VerifiedTalmud.Catalog
/-! 88a:8–9. The one at whose end the witnesses’ names are read is valid; if the signatures lay crosswise they would be read with neither. The flags mark witnesses read at its end and crosswise signatures. Rav signed on the side only on letters and rulings, not on bills of divorce. The flags mark a letter and a bill of divorce. -/
namespace Talmud.RavSignedOnLetters
open Catalog

def paragraph8 : List String := ["אי", "הכי", "סיפא", "דקתני", "ראשו", "של", "זה", "בצד", "סופו", "של", "זה", "והעדים", "באמצע", "את", "שהעדים", "ניקרין", "בסופו", "כשר", "ואי", "דרמי", "כעיברא", "לאו", "בהדי", "האי", "מיקרי", "ולאו", "בהדי", "האי", "מיקרי"]
def paragraph9 : List String := ["אלא", "רב", "בדיסקי", "הוה", "חתים:"]

def words : List String := paragraph8 ++ paragraph9
abbrev valid (witnessesAtEnd sideways : Bool) : Bool := witnessesAtEnd && !sideways
abbrev sideSignatureOk (letter divorce : Bool) : Bool := letter && !divorce

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 30).take 1 = ["רב"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     (words.drop 13).take 5 = ["את", "שהעדים", "ניקרין", "בסופו", "כשר"]) ∧
    (valid true false = true ∧ valid false false = false ∧ valid true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav» = true ∧
     (words.drop 29).take 4 = ["אלא", "רב", "בדיסקי", "הוה"]) ∧
    (sideSignatureOk true false = true ∧ sideSignatureOk false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavSignedOnLetters
