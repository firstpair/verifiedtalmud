import VerifiedTalmud.Catalog
/-! 13b:13. He treats pulling as acquisition in each clause. Once pulling has occurred, the commitment is no longer merely verbal. The name Ravina does not uniquely identify a catalog person here. With neither payment nor pulling, the buyer withdraws from a verbal undertaking. This tests that description without deciding every other transaction. -/
namespace Talmud.PullingAndWithdrawalFromOnesWord
open Catalog

def words : List String := ["רבינא", "אמר", "מדסיפא", "משיכה", "קונה", "רישא", "נמי", "משיכה", "קונה", "ורישא", "הכי", "קאמר", "אם", "לא", "נתן", "ולא", "משך", "יחזור", "מאי", "יחזור", "יחזור", "בדברים"]

abbrev verbalOnly (paid pulled : Bool) := !paid && !pulled

theorem textualCase (p : Bool) :
    ((words.drop 2).take 7 = ["מדסיפא", "משיכה", "קונה", "רישא", "נמי", "משיכה", "קונה"]) ∧
    (verbalOnly p true = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p t : Bool) :
    ((words.drop 12).take 6 = ["אם", "לא", "נתן", "ולא", "משך", "יחזור"] ∧
     (words.drop 20).take 2 = ["יחזור", "בדברים"]) ∧
    (verbalOnly p t = true ↔ p = false ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases t <;> decide

end Talmud.PullingAndWithdrawalFromOnesWord
