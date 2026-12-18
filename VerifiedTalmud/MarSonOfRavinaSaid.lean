import VerifiedTalmud.Catalog
/-! 2b:18. Mar, son of Ravina. Ravina’s. -/
namespace Talmud.MarSonOfRavinaSaid
open Catalog

def words : List String := ["אמר", "מר", "בריה", "דרבינא"]

abbrev speaker2615 : String := "Mar son of Ravina"

def inPassage (p : Person) : Bool :=
  if p = «mar-b-ravina» then decide ((words.drop 0).take 4 = ["אמר", "מר", "בריה", "דרבינא"]) else
  false

theorem textualCase  :
    (inPassage «mar-b-ravina» = true ∧
     (words.drop 0).take 2 = ["אמר", "מר"]) ∧
    (speaker2615 = "Mar son of Ravina") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «mar-b-ravina» = true ∧
     (words.drop 2).take 2 = ["בריה", "דרבינא"]) ∧
    (speaker2615.length > 0) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MarSonOfRavinaSaid
