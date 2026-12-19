import VerifiedTalmud.Catalog
/-! 26a:27. Yes. Rav Chisda. -/
namespace Talmud.RavChisdaSaid
open Catalog

def words : List String := ["אמר", "רב", "חסדא"]

abbrev speaks4614 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 1).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     (words.drop 0).take 1 = ["אמר"]) ∧
    (speaks4614 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-chisda» = true ∧
     (words.drop 1).take 2 = ["רב", "חסדא"]) ∧
    (speaks4614 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavChisdaSaid
