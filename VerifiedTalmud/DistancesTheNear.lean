import VerifiedTalmud.Catalog
/-! 103b:18. The flag says whether the people were near. The near. -/
namespace Talmud.DistancesTheNear
open Catalog

def words : List String := ["מרחקת", "את", "הקרובים"]

abbrev distances2562 (near : Bool) : Bool := near

theorem textualCase  :
    ((words.drop 0).take 1 = ["מרחקת"]) ∧
    (distances2562 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 2 = ["את", "הקרובים"]) ∧
    (distances2562 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DistancesTheNear
