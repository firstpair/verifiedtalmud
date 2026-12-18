import VerifiedTalmud.Catalog
/-! 40a:19. Mar. Ravina’s. -/
namespace Talmud.MarSonOfRavinasMother
open Catalog

def words : List String := ["מר", "בריה", "דרבינא"]

abbrev subject2769 : String := "Mar son of Ravina"

def inPassage (p : Person) : Bool :=
  if p = «mar-b-ravina» then decide ((words.drop 0).take 3 = ["מר", "בריה", "דרבינא"]) else
  false

theorem textualCase  :
    (inPassage «mar-b-ravina» = true ∧
     (words.drop 0).take 1 = ["מר"]) ∧
    (subject2769.length > 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «mar-b-ravina» = true ∧
     (words.drop 1).take 2 = ["בריה", "דרבינא"]) ∧
    (subject2769 = "Mar son of Ravina") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MarSonOfRavinasMother
