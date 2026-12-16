import VerifiedTalmud.Catalog
/-! 25a:16. The question supposes shared reasoning about a possible dissolved embryo. It does not establish that supposition. At fixed turbidity the proposed inference can distinguish the woman and animal only if applicability of the reason differs. -/
namespace Talmud.TheProposedSymmetryOfTurbidFluid
open Catalog

def words : List String := ["אלא", "אי", "אמרת", "בעכור", "מחלוקת", "מכדי", "סברא", "הוא", "מאי", "שנא", "אשה", "ומאי", "שנא", "בהמה"]

abbrev inference445 (turbid commonReason : Bool) := turbid && commonReason

theorem textualCase (c : Bool) :
    ((words.drop 0).take 5 = ["אלא", "אי", "אמרת", "בעכור", "מחלוקת"] ∧
     (words.drop 5).take 3 = ["מכדי", "סברא", "הוא"]) ∧
    (inference445 true c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (w a : Bool) :
    ((words.drop 8).take 6 = ["מאי", "שנא", "אשה", "ומאי", "שנא", "בהמה"]) ∧
    (inference445 true w ≠ inference445 true a ↔ w ≠ a) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases a <;> decide

end Talmud.TheProposedSymmetryOfTurbidFluid
