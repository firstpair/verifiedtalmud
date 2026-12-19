import VerifiedTalmud.Catalog
/-! 50b:13. Yes. Rava. -/
namespace Talmud.RavaSaidOnBond
open Catalog

def words : List String := ["אמר", "רבא"]

abbrev speaks4646 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 0).take 1 = ["אמר"]) ∧
    (speaks4646 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 1).take 1 = ["רבא"]) ∧
    (speaks4646 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.RavaSaidOnBond
