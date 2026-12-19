import VerifiedTalmud.Catalog
/-! 14b:8. Hold the service vessel valid. A theory requiring intent differs from automatic effect only when placement occurs without intent. On the rephrasing the baraita describes intentional placement. Both candidate rules predict the same effect in such a case, leaving the disputed case open. -/
namespace Talmud.PurposeOrSecondActInTheVessel
open Catalog

def words : List String := ["ונותנה", "לכלי", "שרת", "ומקדשה", "בכלי", "שרת", "שמעת", "מינה", "כלי", "שרת", "אין", "מקדשין", "אלא", "מדעת", "אימא", "נותנה", "בכלי", "שרת", "לקדשה", "בכלי", "שרת"]

def sanctifies (requiresIntent placed intended : Bool) := placed && (!requiresIntent || intended)

theorem textualCase (placed intended : Bool) :
    ((words.drop 0).take 6 = ["ונותנה", "לכלי", "שרת", "ומקדשה", "בכלי", "שרת"] ∧
     (words.drop 10).take 4 = ["אין", "מקדשין", "אלא", "מדעת"]) ∧
    (sanctifies true placed intended ≠ sanctifies false placed intended ↔ placed = true ∧ intended = false) := by
  refine ⟨by decide, ?_⟩
  cases placed <;> cases intended <;> decide

theorem consequence (rule : Bool) :
    ((words.drop 14).take 7 = ["אימא", "נותנה", "בכלי", "שרת", "לקדשה", "בכלי", "שרת"]) ∧
    (sanctifies rule true true = true ∧ sanctifies rule true false = !rule) := by
  refine ⟨by decide, ?_⟩
  cases rule <;> decide

end Talmud.PurposeOrSecondActInTheVessel
