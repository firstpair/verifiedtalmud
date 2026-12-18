import VerifiedTalmud.Catalog
/-! 23a:1. Wine; the flag says whether the verse names it. “And you shall eat.” -/
namespace Talmud.WineIsEaten
open Catalog

def words : List String := ["ותירוש", "חמרא", "הוא", "וכתיב", "ואכלת"]

abbrev drinkingIsEating2859 (tirosh : Bool) : Bool := tirosh

theorem textualCase  :
    ((words.drop 0).take 3 = ["ותירוש", "חמרא", "הוא"]) ∧
    (drinkingIsEating2859 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 2 = ["וכתיב", "ואכלת"]) ∧
    (drinkingIsEating2859 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WineIsEaten
