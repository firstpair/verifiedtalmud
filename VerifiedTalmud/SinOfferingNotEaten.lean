import VerifiedTalmud.Catalog
/-! 6a:1. The flag says whether it is compared to the one left to die. No. -/
namespace Talmud.SinOfferingNotEaten
open Catalog

def words : List String := ["אף", "חטאת", "לא", "נאכלת"]

abbrev eaten2521 (likeTheOther : Bool) : Bool := !likeTheOther

theorem textualCase  :
    ((words.drop 0).take 2 = ["אף", "חטאת"]) ∧
    (eaten2521 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 2 = ["לא", "נאכלת"]) ∧
    (eaten2521 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SinOfferingNotEaten
