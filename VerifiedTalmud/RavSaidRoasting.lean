import VerifiedTalmud.Catalog
/-! 76a:16. Yes. Rav. -/
namespace Talmud.RavSaidRoasting
open Catalog

def words : List String := ["אמר", "רב"]

abbrev speaks4672 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 2 = ["אמר", "רב"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     (words.drop 0).take 1 = ["אמר"]) ∧
    (speaks4672 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav» = true ∧
     (words.drop 1).take 1 = ["רב"]) ∧
    (speaks4672 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavSaidRoasting
