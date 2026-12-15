import VerifiedTalmud.Catalog
/-! 112a:1. Classify the durations in this account of omitted hand washing as textual reports. Compare counts of days without assuming cumulative effects. -/
namespace Talmud.ThreeReportedPeriodsOfFear
open Catalog

def words : List String := ["דמסוכר", "ולא", "משי", "ידיה", "מפחיד", "שבעה", "יומי", "דשקיל", "מזייה", "ולא", "משי", "ידיה", "מפחיד", "תלתא", "יומי", "דשקיל", "טופריה", "ולא", "משי", "ידיה", "מפחיד", "חד", "יומא", "ולא", "ידע", "מאי", "קא", "מפחיד", "ידא", "אאוסיא", "דרגא", "לפחדא", "ידא", "אפותא", "דרגא", "לשינתא"]

inductive Occasion where | bloodletting | haircut | nails deriving DecidableEq
def reportedDays : Occasion → Nat
  | .bloodletting => 7
  | .haircut => 3
  | .nails => 1

theorem textualCase (a : Occasion) :
    ((words.drop 0).take 7 = ["דמסוכר", "ולא", "משי", "ידיה", "מפחיד", "שבעה", "יומי"] ∧
     (words.drop 7).take 8 = ["דשקיל", "מזייה", "ולא", "משי", "ידיה", "מפחיד", "תלתא", "יומי"]) ∧
    (reportedDays a > 3 ↔ a = .bloodletting) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    ((words.drop 15).take 8 = ["דשקיל", "טופריה", "ולא", "משי", "ידיה", "מפחיד", "חד", "יומא"]) ∧
    (reportedDays .bloodletting = reportedDays .haircut + reportedDays .nails + 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeReportedPeriodsOfFear
