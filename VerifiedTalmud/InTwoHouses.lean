import VerifiedTalmud.Catalog
/-! 48b:1. The flag says whether in one house. Two houses. -/
namespace Talmud.InTwoHouses
open Catalog

def words : List String := ["בשני", "בתים"]

abbrev join3421 (sameHouse : Bool) : Bool := sameHouse

theorem textualCase  :
    ((words.drop 0).take 1 = ["בשני"]) ∧
    (join3421 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["בתים"]) ∧
    (join3421 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.InTwoHouses
