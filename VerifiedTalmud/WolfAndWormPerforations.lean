import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 49a:9–10. The first flag marks a perforation made before the slaughter, the second that it can be attributed to another cause. We attribute a perforation to the wolf, so the animal stays kosher. Rav Yosef bar Dosai and the Rabbis dispute whether the worm emerged before or after the slaughter; the halakha is after, so the animal is kosher. -/
namespace Talmud.WolfAndWormPerforations
open Catalog

def paragraph9 : List String := ["אמר", "רב", "משרשיא", "כוותיה", "דאבוה", "דאבא", "מסתברא", "דהא", "תלינן", "בזאב"]
def paragraph10 : List String := ["מורנא", "פליגי", "בה", "רב", "יוסף", "בר", "דוסאי", "ורבנן", "חד", "אמר", "קודם", "שחיטה", "פריש", "וחד", "אמר", "לאחר", "שחיטה", "פריש", "והלכתא", "לאחר", "שחיטה", "פריש:"]

def words : List String := paragraph9 ++ paragraph10
abbrev tereifa (beforeSlaughter attributable : Bool) := beforeSlaughter && !attributable

def inPassage (p : Person) : Bool :=
  if p = «rav-mesharshiya» then decide ((words.drop 0).take 3 = ["אמר", "רב", "משרשיא"]) else
  if p = «rav-yosef-b-dosai» then decide ((words.drop 13).take 4 = ["רב", "יוסף", "בר", "דוסאי"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rav-mesharshiya» = true ∧
     inPassage «rav-yosef-b-dosai» = true ∧
     (words.drop 7).take 3 = ["דהא", "תלינן", "בזאב"]) ∧
    (tereifa b true = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-mesharshiya» = true ∧
     inPassage «rav-yosef-b-dosai» = true ∧
     (words.drop 28).take 3 = ["והלכתא", "לאחר", "שחיטה"]) ∧
    (tereifa false a = false ∧ tereifa true false = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.WolfAndWormPerforations
