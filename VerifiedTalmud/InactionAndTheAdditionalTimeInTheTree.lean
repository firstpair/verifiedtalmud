import VerifiedTalmud.Catalog
/-! 100b:1. Count additional intervals of transgression during delay. In the first comparison inaction incurs none. Remaining in the tree adds one for every interval. This is the proposed distinction in the alternative argument from 100a. Among delays, only zero avoids all additional intervals. -/
namespace Talmud.InactionAndTheAdditionalTimeInTheTree
open Catalog

def words : List String := ["דלא", "קא", "עביד", "איסורא", "אבל", "הכא", "דקא", "עביד", "איסורא", "הכי", "נמי", "דירד"]

abbrev added145 (ongoing : Bool) (delay : Nat) := if ongoing then delay else 0

theorem textualCase (n : Nat) :
    ((words.drop 0).take 4 = ["דלא", "קא", "עביד", "איסורא"] ∧
     (words.drop 4).take 5 = ["אבל", "הכא", "דקא", "עביד", "איסורא"]) ∧
    (0 < n → added145 false n < added145 true n) := by
  refine ⟨by decide, ?_⟩
  simp [added145]

theorem consequence (n : Nat) :
    ((words.drop 9).take 3 = ["הכי", "נמי", "דירד"]) ∧
    (added145 true n = added145 true 0 ↔ n = 0) := by
  refine ⟨by decide, ?_⟩
  simp [added145]

end Talmud.InactionAndTheAdditionalTimeInTheTree
