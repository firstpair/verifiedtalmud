import VerifiedTalmud.Catalog
/-! 28b:18. The introduction leads into the funeral and bridal escort rule. Assume the escort is needed and too few other people are available. With sufficient attendance the reason to interrupt study in this account falls away. The continuation is 29a:1. -/
namespace Talmud.InterruptionForEscort
open Catalog

def words : List String := ["ת\"ר"]

def context29ap1 : List String := ["מבטלין", "ת\"ת", "להוצאת", "המת", "ולהכנסת", "הכלה", "אמרו", "עליו", "על", "ר'", "יהודה", "בר'", "אילעאי", "שהיה", "מבטל", "ת\"ת", "להוצאת", "המת", "ולהכנסת", "הכלה", "בד\"א", "בשאין", "שם", "כל", "צורכו", "אבל", "יש", "שם", "כל", "צורכו", "אין", "מבטלין"]
def interruptStudy (escortNeeded enoughOthers : Bool) : Bool := escortNeeded && !enoughOthers

theorem textualCase  :
    ((words.drop 0).take 1 = ["ת\"ר"]) ∧
    ((context29ap1.drop 20).take 12 = ["בד\"א", "בשאין", "שם", "כל", "צורכו", "אבל", "יש", "שם", "כל", "צורכו", "אין", "מבטלין"] ∧ (interruptStudy true false = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (escortNeeded enoughOthers : Bool) :
    ((words.drop 0).take 1 = ["ת\"ר"]) ∧
    ((context29ap1.drop 20).take 12 = ["בד\"א", "בשאין", "שם", "כל", "צורכו", "אבל", "יש", "שם", "כל", "צורכו", "אין", "מבטלין"] ∧ (interruptStudy escortNeeded enoughOthers = true → enoughOthers = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases escortNeeded <;> cases enoughOthers <;> decide

end Talmud.InterruptionForEscort
