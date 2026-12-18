import VerifiedTalmud.Catalog
/-! 108b:1. They will continue; the flag says whether they were warned. The vineyards. -/
namespace Talmud.PathThroughTheVineyards
open Catalog

def words : List String := ["א\"כ", "לא", "נפנה", "דרך", "כרמים"]

abbrev continue2564 (warned : Bool) : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["א\"כ", "לא", "נפנה"]) ∧
    (continue2564 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 2 = ["דרך", "כרמים"]) ∧
    (continue2564 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PathThroughTheVineyards
