import VerifiedTalmud.Catalog
/-! 9b:9. The predicate means only that neither proposed exigency bars generalization. Treat each explanation as sufficient independently. The second report invokes potential loss of a large quantity of pure items. -/
namespace Talmud.TwoExplanationsOfExigentCircumstances
open Catalog

def words : List String := ["אמרו", "לו", "אין", "שעת", "הדחק", "ראיה", "מאי", "שעת", "הדחק", "איכא", "דאמרי", "שני", "בצורת", "הוו", "איכא", "דאמרי", "טהרות", "אפיש", "לעבידא", "וחשו", "רבנן", "להפסד", "דטהרות"]

abbrev generalize61 (famine risk : Bool) := !(famine || risk)

theorem textualCase (r : Bool) :
    ((words.drop 2).take 4 = ["אין", "שעת", "הדחק", "ראיה"] ∧
     (words.drop 9).take 5 = ["איכא", "דאמרי", "שני", "בצורת", "הוו"]) ∧
    (generalize61 true r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    ((words.drop 14).take 9 = ["איכא", "דאמרי", "טהרות", "אפיש", "לעבידא", "וחשו", "רבנן", "להפסד", "דטהרות"]) ∧
    (generalize61 false r = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TwoExplanationsOfExigentCircumstances
