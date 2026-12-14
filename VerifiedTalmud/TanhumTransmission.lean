import VerifiedTalmud.Catalog
/-! 21b:13. Record the attribution given in this line. Rav Kahana, who reports it, is not modeled because several sages bear that name. The chain recorded here stops with Rabbi Tanḥum. -/
namespace Talmud.TanhumTransmission
open Catalog

def words : List String := ["אמר", "רב", "כהנא", "דרש", "רב", "נתן", "בר", "מניומי", "משמיה", "דרבי", "תנחום"]

abbrev source (p : Person) : Option Person := if p = «rabbi-natan-b-manyumi» then some «rabbi-tanchum» else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-natan-b-manyumi» then decide ((words.drop 5).take 3 = ["נתן", "בר", "מניומי"]) else
  if p = «rabbi-tanchum» then decide ((words.drop 10).take 1 = ["תנחום"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-natan-b-manyumi» = true ∧
     inPassage «rabbi-tanchum» = true ∧
     (words.drop 3).take 8 = ["דרש", "רב", "נתן", "בר", "מניומי", "משמיה", "דרבי", "תנחום"]) ∧
    (source «rabbi-natan-b-manyumi» = some «rabbi-tanchum») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-natan-b-manyumi» = true ∧
     inPassage «rabbi-tanchum» = true ∧
     (words.drop 0).take 4 = ["אמר", "רב", "כהנא", "דרש"]) ∧
    (source «rabbi-tanchum» = none ∧ source «rabbi-natan-b-manyumi» ≠ source «rabbi-tanchum») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TanhumTransmission
