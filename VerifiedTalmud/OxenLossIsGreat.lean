import VerifiedTalmud.Catalog
/-! 30a:1. Yes. Great loss. -/
namespace Talmud.OxenLossIsGreat
open Catalog

def words : List String := ["בתורי", "דנפיש", "פסידייהו:"]

abbrev greatLoss4096 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["בתורי"]) ∧
    (greatLoss4096 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 2 = ["דנפיש", "פסידייהו:"]) ∧
    (greatLoss4096 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OxenLossIsGreat
