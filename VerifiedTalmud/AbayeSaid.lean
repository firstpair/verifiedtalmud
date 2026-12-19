import VerifiedTalmud.Catalog
/-! 76a:27. Yes. Abaye. -/
namespace Talmud.AbayeSaid
open Catalog

def words : List String := ["אמר", "אביי"]

abbrev speaks4623 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 1 = ["אמר"]) ∧
    (speaks4623 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 1).take 1 = ["אביי"]) ∧
    (speaks4623 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbayeSaid
