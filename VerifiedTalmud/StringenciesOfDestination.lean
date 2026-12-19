import VerifiedTalmud.Catalog
/-! 51b:5. Destination stringencies. No. -/
namespace Talmud.StringenciesOfDestination
open Catalog

def words : List String := ["ההולך", "ממקום", "וכו':", "בשלמא", "ההולך", "ממקום", "שעושין", "למקום", "שאין", "עושין", "נותנין", "עליו", "חומרי", "מקום", "שהלך", "לשם", "ואל", "ישנה", "אדם", "מפני", "המחלוקת", "ולא", "ליעביד"]

abbrev stringent4526 : Bool := true

theorem textualCase  :
    ((words.drop 10).take 6 = ["נותנין", "עליו", "חומרי", "מקום", "שהלך", "לשם"]) ∧
    (stringent4526 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 16).take 5 = ["ואל", "ישנה", "אדם", "מפני", "המחלוקת"]) ∧
    (stringent4526 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StringenciesOfDestination
