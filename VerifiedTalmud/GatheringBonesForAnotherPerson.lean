import VerifiedTalmud.Catalog
/-! 92a:4. The objection assumes contact by the person who gathered the bones. The stated schedule includes two later days. For a beneficiary without personal contact the cited two-day requirement does not arise on this ground. Other sources of impurity are outside the model. -/
namespace Talmud.GatheringBonesForAnotherPerson
open Catalog

def words : List String := ["השומע", "על", "מתו", "וכו':", "מלקט", "עצמות", "הא", "בעי", "הזאת", "שלישי", "ושביעי", "אימא", "שליקטו", "לו", "עצמות:"]

abbrev days125 (contact : Bool) := if contact then [3,7] else ([] : List Nat)

theorem textualCase  :
    ((words.drop 4).take 7 = ["מלקט", "עצמות", "הא", "בעי", "הזאת", "שלישי", "ושביעי"]) ∧
    ((days125 true).length = 2 ∧ 3 ∈ days125 true ∧ 7 ∈ days125 true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    ((words.drop 11).take 4 = ["אימא", "שליקטו", "לו", "עצמות:"]) ∧
    (days125 c = [] ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.GatheringBonesForAnotherPerson
