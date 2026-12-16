import VerifiedTalmud.Catalog
/-! 14b:1. Rabbi Yosei’s treatment of the remainder is the premise. Without the proposed inference the direct case still needs independent support. If the indirect case suffices and direct intent is at least as strong, the challenge extends piggul to both thighs even without separate evidence. -/
namespace Talmud.TheTwoThighsInTheChallenge
open Catalog

def words : List String := ["מיפגלי", "הכא", "דחשיב", "בהו", "בזביחה", "גופה", "לא", "כ\"ש"]

abbrev reach703 (indirect monotone direct : Bool) := (indirect && monotone) || direct

theorem textualCase (d : Bool) :
    ((words.drop 0).take 1 = ["מיפגלי"]) ∧
    (reach703 true false d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (i m : Bool) :
    ((words.drop 1).take 7 = ["הכא", "דחשיב", "בהו", "בזביחה", "גופה", "לא", "כ\"ש"]) ∧
    (reach703 i m false = true ↔ i = true ∧ m = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> cases m <;> decide

end Talmud.TheTwoThighsInTheChallenge
