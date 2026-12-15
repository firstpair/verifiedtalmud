import VerifiedTalmud.Catalog
/-! 102b:15. Assume two tenths were vowed in two vessels and initially brought together. Separation before offering restores the specified arrangement. Use the aligned explanation of the mixture rule requiring a separate handful from each offering. -/
namespace Talmud.CorrectingTheTwoVesselVow
open Catalog

def words : List String := ["הרי", "עלי", "שני", "עשרונות", "להביא", "בשני", "כלים", "והביא", "בכלי", "אחד", "אמרו", "לו", "בשני", "כלים", "נדרת", "הקריבן", "בשני", "כלים", "כשרין", "נתנו", "לכלי", "אחד", "כשתי", "מנחות", "שנתערבו:"]

abbrev valid (separated separateHandfuls : Bool) := separated || separateHandfuls

theorem textualCase (h : Bool) :
    ((words.drop 7).take 3 = ["והביא", "בכלי", "אחד"] ∧
     (words.drop 15).take 4 = ["הקריבן", "בשני", "כלים", "כשרין"]) ∧
    (valid true h = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    ((words.drop 19).take 6 = ["נתנו", "לכלי", "אחד", "כשתי", "מנחות", "שנתערבו:"]) ∧
    (valid false h ≠ valid true h ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.CorrectingTheTwoVesselVow
