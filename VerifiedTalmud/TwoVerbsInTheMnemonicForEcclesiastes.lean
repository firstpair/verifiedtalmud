import VerifiedTalmud.Catalog
/-! 10a:19. Use the following expositions at 10a:20–21 to disambiguate the mnemonic. False denotes learning and true teaching. Retain the Ravina identity used in the immediately following exposition on teaching many students. -/
namespace Talmud.TwoVerbsInTheMnemonicForEcclesiastes
open Catalog

def words : List String := ["(סימן", "אשי", "ללמוד", "רבינא", "ללמד)"]

abbrev speaker1521 (teach : Bool) := if teach then «ravina-(i)» else «rav-ashi»

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 1).take 1 = ["אשי"]) else
  if p = «ravina-(i)» then decide ((words.drop 3).take 1 = ["רבינא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 1).take 4 = ["אשי", "ללמוד", "רבינא", "ללמד)"]) ∧
    (speaker1521 t = «rav-ashi» ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (t : Bool) :
    (inPassage «rav-ashi» = true ∧
     inPassage «ravina-(i)» = true ∧
     (words.drop 1).take 4 = ["אשי", "ללמוד", "רבינא", "ללמד)"]) ∧
    (speaker1521 t = «ravina-(i)» ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.TwoVerbsInTheMnemonicForEcclesiastes
