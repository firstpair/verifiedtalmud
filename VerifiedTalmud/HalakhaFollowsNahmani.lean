import VerifiedTalmud.Catalog
/-! 34b:1. The flag says whether one follows Naḥmani. Naḥmani. -/
namespace Talmud.HalakhaFollowsNahmani
open Catalog

def words : List String := ["והלכתא", "כנחמני:"]

abbrev disregarded3083 (abaye : Bool) : Bool := abaye

theorem textualCase  :
    ((words.drop 0).take 1 = ["והלכתא"]) ∧
    (disregarded3083 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["כנחמני:"]) ∧
    (disregarded3083 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HalakhaFollowsNahmani
