import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 21b:13. Record the attribution given in this line. The chain recorded here stops with Rabbi Tanḥum. -/
namespace Talmud.TanhumTransmission
open Catalog

def words : List String := ["אמר", "רב", "כהנא", "דרש", "רב", "נתן", "בר", "מניומי", "משמיה", "דרבי", "תנחום"]

abbrev source (p : Person) : Option Person := if p = «rabbi-natan-b-manyumi» then some «rabbi-tanchum» else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-b-manyumi» then decide ((words.drop 5).take 3 = ["נתן", "בר", "מניומי"]) else
  if p = «rabbi-tanchum» then decide ((words.drop 10).take 1 = ["תנחום"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rav-kahana-unspecified-bavli» then decide ((words.drop 1).take 2 = ["רב", "כהנא"]) else
  false

theorem textualCase  :
    (participant «rav-kahana-unspecified-bavli» = true) ∧
    ((inPassage «rabbi-natan-b-manyumi» = true ∧
     inPassage «rabbi-tanchum» = true ∧
     (words.drop 3).take 8 = ["דרש", "רב", "נתן", "בר", "מניומי", "משמיה", "דרבי", "תנחום"]) ∧
    (source «rabbi-natan-b-manyumi» = some «rabbi-tanchum»)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (participant «rav-kahana-unspecified-bavli» = true) ∧
    ((inPassage «rabbi-natan-b-manyumi» = true ∧
     inPassage «rabbi-tanchum» = true ∧
     (words.drop 0).take 4 = ["אמר", "רב", "כהנא", "דרש"]) ∧
    (source «rabbi-tanchum» = none ∧ source «rabbi-natan-b-manyumi» ≠ source «rabbi-tanchum»)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TanhumTransmission
