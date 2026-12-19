import VerifiedTalmud.Catalog
/-! 48b:19. Yes. Rav Huna. -/
namespace Talmud.RavHunaSaid
open Catalog

def words : List String := ["אמר", "רב", "הונא"]

abbrev speaks4616 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 1).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase  :
    (inPassage «rav-huna» = true ∧
     (words.drop 0).take 1 = ["אמר"]) ∧
    (speaks4616 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-huna» = true ∧
     (words.drop 1).take 2 = ["רב", "הונא"]) ∧
    (speaks4616 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavHunaSaid
