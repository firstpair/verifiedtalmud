import VerifiedTalmud.Catalog
/-! 80b:1. Compare only transfers between the two purposes after the original purchase. True denotes bread funds. The destination is always the opposite designation. -/
namespace Talmud.SurplusesForTheThanksOfferingAndBread
open Catalog

def words : List String := ["ונתותרו", "מביא", "בהן", "לחם", "ללחמי", "תודה", "ונתותרו", "אין", "מביא", "בהן", "תודה"]

abbrev crossUse (fromBread toBread : Bool) := !fromBread && toBread

theorem textualCase  :
    ((words.drop 0).take 4 = ["ונתותרו", "מביא", "בהן", "לחם"] ∧
     (words.drop 4).take 7 = ["ללחמי", "תודה", "ונתותרו", "אין", "מביא", "בהן", "תודה"]) ∧
    (crossUse false true = true ∧ crossUse true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    ((words.drop 1).take 3 = ["מביא", "בהן", "לחם"] ∧
     (words.drop 7).take 4 = ["אין", "מביא", "בהן", "תודה"]) ∧
    (crossUse b (!b) = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.SurplusesForTheThanksOfferingAndBread
