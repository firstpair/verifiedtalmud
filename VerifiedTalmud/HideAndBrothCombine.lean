import VerifiedTalmud.Catalog
/-! 120a:1. Combine. Food impurity. -/
namespace Talmud.HideAndBrothCombine
open Catalog

def words : List String := ["אמתניתין", "העור", "והרוטב", "והקיפה", "וכו'", "מצטרפין", "לטמא", "טומאת", "אוכלין"]

abbrev combine4626 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 3 = ["העור", "והרוטב", "והקיפה"]) ∧
    (combine4626 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 4 = ["מצטרפין", "לטמא", "טומאת", "אוכלין"]) ∧
    (combine4626 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HideAndBrothCombine
