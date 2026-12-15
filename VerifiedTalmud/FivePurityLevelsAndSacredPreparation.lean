import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 19b:5–6. Begin with four and separate tithes from ordinary food as in the Rabbis’ reading. Compare purity standards only. Do not transfer ownership or consecration. -/
namespace Talmud.FivePurityLevelsAndSacredPreparation
open Catalog

def paragraph5 : List String := ["רב", "אחא", "בר", "אדא", "מתני", "לה", "בסיפא", "חמש", "מעלות", "ומוקי", "לה", "כולה", "כרבנן"]
def paragraph6 : List String := ["אמר", "רב", "מרי", "שמע", "מינה", "חולין", "שנעשו", "על", "טהרת", "הקודש", "כקודש", "דמו", "ממאי"]

def words : List String := paragraph5 ++ paragraph6
abbrev countLevels (splitTithe : Bool) := if splitTithe then 4 + 1 else 4
abbrev sacredStandard (sacred prepared : Bool) := sacred || prepared

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-adda» then decide ((words.drop 0).take 4 = ["רב", "אחא", "בר", "אדא"]) else
  if p = «rav-mari-b-rachel» then decide ((words.drop 14).take 2 = ["רב", "מרי"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rav-aha-b-adda» = true ∧
     inPassage «rav-mari-b-rachel» = true ∧
     (words.drop 0).take 13 = ["רב", "אחא", "בר", "אדא", "מתני", "לה", "בסיפא", "חמש", "מעלות", "ומוקי", "לה", "כולה", "כרבנן"]) ∧
    (countLevels t = 5 ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (p : Bool) :
    (inPassage «rav-aha-b-adda» = true ∧
     inPassage «rav-mari-b-rachel» = true ∧
     (words.drop 13).take 12 = ["אמר", "רב", "מרי", "שמע", "מינה", "חולין", "שנעשו", "על", "טהרת", "הקודש", "כקודש", "דמו"]) ∧
    (sacredStandard false p = sacredStandard true false ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.FivePurityLevelsAndSacredPreparation
