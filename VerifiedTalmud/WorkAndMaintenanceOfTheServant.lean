import VerifiedTalmud.Catalog
/-! 93a:1. Model the premise of the objection about a minor servant, limited to the two considerations stated in the explanation. Test the apparent ability to waive eating rights under the second premise. The question remains open here. -/
namespace Talmud.WorkAndMaintenanceOfTheServant
open Catalog

def words : List String := ["הניחא", "למאן", "דאמר", "אין", "הרב", "יכול", "לומר", "לעבד", "עשה", "עמי", "ואיני", "זנך", "שפיר", "אלא", "למאן", "דאמר", "יכול", "הרב", "לומר", "לעבד", "עשה", "עמי", "ואיני", "זנך", "מאי", "איכא", "למימר"]

abbrev waiverPossible (mayWithhold controlsEarnings : Bool) := mayWithhold && controlsEarnings

theorem textualCase (e : Bool) :
    ((words.drop 0).take 13 = ["הניחא", "למאן", "דאמר", "אין", "הרב", "יכול", "לומר", "לעבד", "עשה", "עמי", "ואיני", "זנך", "שפיר"]) ∧
    (waiverPossible false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (e : Bool) :
    ((words.drop 13).take 14 = ["אלא", "למאן", "דאמר", "יכול", "הרב", "לומר", "לעבד", "עשה", "עמי", "ואיני", "זנך", "מאי", "איכא", "למימר"]) ∧
    (waiverPossible true e = true ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.WorkAndMaintenanceOfTheServant
