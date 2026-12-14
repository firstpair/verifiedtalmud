import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 66b:12. Record the attribution stated in this paragraph. The chain has one link. The ruling permits placing a cup on the navel on Shabbat. -/
namespace Talmud.CuppingGlassOnShabbat
open Catalog

def words : List String := ["אמר", "אבין", "בר", "הונא", "אמר", "רב", "חמא", "בר", "גוריא", "סחופי", "כסא", "אטיבורי", "בשבתא", "שפיר", "דמי"]

abbrev source (p : Person) : Option Person := if p = «avin-b-huna» then some «rav-hama-b-gurya» else none

def inPassage (p : Person) : Bool :=
  if p = «avin-b-huna» then decide ((words.drop 1).take 3 = ["אבין", "בר", "הונא"]) else
  if p = «rav-hama-b-gurya» then decide ((words.drop 6).take 3 = ["חמא", "בר", "גוריא"]) else
  false

theorem textualCase  :
    (inPassage «avin-b-huna» = true ∧
     inPassage «rav-hama-b-gurya» = true ∧
     (words.drop 0).take 9 = ["אמר", "אבין", "בר", "הונא", "אמר", "רב", "חמא", "בר", "גוריא"]) ∧
    (source «avin-b-huna» = some «rav-hama-b-gurya») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «avin-b-huna» = true ∧
     inPassage «rav-hama-b-gurya» = true ∧
     (words.drop 9).take 6 = ["סחופי", "כסא", "אטיבורי", "בשבתא", "שפיר", "דמי"]) ∧
    (source «rav-hama-b-gurya» = none ∧ source «avin-b-huna» ≠ source «rav-hama-b-gurya») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CuppingGlassOnShabbat
