import VerifiedTalmud.Catalog
/-! 24a:1. The flag says whether the majority is sown. It is a large karpef and forbidden. -/
namespace Talmud.NullifiedByTheMajority
open Catalog

def words : List String := ["בטיל", "ליה", "לגבי", "רובה", "והוה", "ליה", "קרפף", "יותר", "מבית", "סאתים", "ואסור"]

abbrev permitted2997 (sownMajority : Bool) : Bool := !sownMajority

theorem textualCase  :
    ((words.drop 0).take 4 = ["בטיל", "ליה", "לגבי", "רובה"]) ∧
    (permitted2997 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 7 = ["והוה", "ליה", "קרפף", "יותר", "מבית", "סאתים", "ואסור"]) ∧
    (permitted2997 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NullifiedByTheMajority
