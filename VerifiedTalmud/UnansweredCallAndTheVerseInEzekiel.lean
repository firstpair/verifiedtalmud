import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 92b:14. Rava asks for a source. Treat a call and an attempted purification as offers of help, with silence and failure to respond playing corresponding roles. Model the sequence in Rabba bar Mari’s reply as an analogy about discontinuing help. -/
namespace Talmud.UnansweredCallAndTheVerseInEzekiel
open Catalog

def words : List String := ["אמר", "ליה", "רבא", "לרבה", "בר", "מרי", "מנא", "הא", "מילתא", "דאמרי", "אינשי", "קרית", "חברך", "ולא", "ענך", "רמי", "גודא", "רבה", "שדי", "ביה", "א\"ל", "(יחזקאל", "כד,", "יג)", "יען", "טהרתיך", "ולא", "טהרת", "מטומאתך", "לא", "תטהרי", "עוד"]

abbrev discontinue (attempt accepted : Bool) := attempt && !accepted

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["רבא"]) else
  if p = «rabbah-b-mari» then decide ((words.drop 3).take 3 = ["לרבה", "בר", "מרי"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbah-b-mari» = true ∧
     (words.drop 11).take 4 = ["קרית", "חברך", "ולא", "ענך"] ∧
     (words.drop 24).take 4 = ["יען", "טהרתיך", "ולא", "טהרת"]) ∧
    (discontinue true a = true ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (p : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbah-b-mari» = true ∧
     (words.drop 24).take 8 = ["יען", "טהרתיך", "ולא", "טהרת", "מטומאתך", "לא", "תטהרי", "עוד"]) ∧
    (discontinue p false = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.UnansweredCallAndTheVerseInEzekiel
