import VerifiedTalmud.Catalog
/-! 37b:4. The flag says whether one follows Ravina. As Ravina. -/
namespace Talmud.AsRavinaExplained
open Catalog

def words : List String := ["הכא", "נמי", "כדרבינא"]

abbrev explained2783 (ravina : Bool) : Bool := ravina

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 2).take 1 = ["כדרבינא"]) else
  false

theorem textualCase  :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 0).take 2 = ["הכא", "נמי"]) ∧
    (explained2783 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 2).take 1 = ["כדרבינא"]) ∧
    (explained2783 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AsRavinaExplained
