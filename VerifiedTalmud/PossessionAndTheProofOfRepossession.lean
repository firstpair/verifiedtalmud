import VerifiedTalmud.Catalog
/-! 14b:1–2. Use the inspection along the boundaries as the act of possession. Hold the other facts of the objection fixed. In the alternative report distinguish reimbursement upon documentary proof from undoing the transaction. -/
namespace Talmud.PossessionAndTheProofOfRepossession
open Catalog

def paragraph1 : List String := ["יכול", "לחזור", "בו", "משהחזיק", "בה", "אינו", "יכול", "לחזור", "בו", "דא\"ל", "חייתא", "דקטרי", "סברת", "וקבלת", "מאימתי", "הויא", "חזקה", "מכי", "דייש", "אמצרי"]
def paragraph2 : List String := ["ואיכא", "דאמרי", "אפילו", "באחריות", "נמי", "דאמר", "ליה", "אחוי", "טרפך", "ואשלם", "לך"]

def words : List String := paragraph1 ++ paragraph2
abbrev withdraw (walked : Bool) := !walked
abbrev reimbursement (guarantee proof : Bool) := guarantee && proof

theorem textualCase (w : Bool) :
    ((words.drop 3).take 6 = ["משהחזיק", "בה", "אינו", "יכול", "לחזור", "בו"] ∧
     (words.drop 17).take 3 = ["מכי", "דייש", "אמצרי"]) ∧
    (withdraw w = true ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (p : Bool) :
    ((words.drop 22).take 3 = ["אפילו", "באחריות", "נמי"] ∧
     (words.drop 27).take 4 = ["אחוי", "טרפך", "ואשלם", "לך"]) ∧
    ((withdraw true = false ∧ reimbursement true p = true) ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.PossessionAndTheProofOfRepossession
