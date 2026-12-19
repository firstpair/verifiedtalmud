import VerifiedTalmud.Catalog
/-! 49a:7. Raised. Return at once. -/
namespace Talmud.BetrothalMealReturn
open Catalog

def words : List String := ["גמ׳", "ורמינהו", "ההולך", "לאכול", "סעודת", "אירוסין", "בבית", "חמיו", "ולשבות", "שביתת", "הרשות", "יחזור", "מיד"]

abbrev returns3653 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["גמ׳", "ורמינהו"]) ∧
    (returns3653 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 11 = ["ההולך", "לאכול", "סעודת", "אירוסין", "בבית", "חמיו", "ולשבות", "שביתת", "הרשות", "יחזור", "מיד"]) ∧
    (returns3653 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BetrothalMealReturn
