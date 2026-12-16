import VerifiedTalmud.Catalog
/-! 128b:20. Model the stated reassurance by the companion’s ability to see and assist. The rejected test requires the woman herself to see. Hold the need for light and the companion’s ability fixed in this account of reassurance. -/
namespace Talmud.TheLampAndTheCompanionsSight
open Catalog

def words : List String := ["אמר", "מר", "אם", "היתה", "צריכה", "לנר", "חבירתה", "מדלקת", "לה", "את", "הנר", "פשיטא", "לא", "צריכא", "בסומא", "מהו", "דתימא", "כיון", "דלא", "חזיא", "אסור", "קא", "משמע", "לן", "איתובי", "מיתבא", "דעתה", "סברא", "אי", "איכא", "מידי", "חזיא", "חבירתא", "ועבדה", "לי:"]

abbrev direct111 (needs sees : Bool) := needs && sees
abbrev supported111 (needs sees companion : Bool) := needs && (sees || companion)

theorem textualCase (n s c : Bool) :
    ((words.drop 12).take 3 = ["לא", "צריכא", "בסומא"] ∧
     (words.drop 17).take 3 = ["כיון", "דלא", "חזיא"] ∧
     (words.drop 24).take 3 = ["איתובי", "מיתבא", "דעתה"] ∧
     (words.drop 31).take 4 = ["חזיא", "חבירתא", "ועבדה", "לי:"]) ∧
    (supported111 n s c ≠ direct111 n s ↔ n = true ∧ s = false ∧ c = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases s <;> cases c <;> decide

theorem consequence (s : Bool) :
    ((words.drop 2).take 4 = ["אם", "היתה", "צריכה", "לנר"] ∧
     (words.drop 28).take 7 = ["אי", "איכא", "מידי", "חזיא", "חבירתא", "ועבדה", "לי:"]) ∧
    (supported111 true s true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.TheLampAndTheCompanionsSight
