import VerifiedTalmud.Catalog
/-! 28b:9. True denotes the herd phrase. The proposed reversal assigns the worship exclusion to the broader cattle phrase instead. The two exclusions trade places. False represents the other excluded category in the question. -/
namespace Talmud.ReversingTheAnimalExclusions
open Catalog

def words : List String := ["ואיפוך", "אנא", "מן", "הבהמה", "להוציא", "את", "הנעבד", "מן", "הבקר", "להוציא", "רובע", "ונרבע"]

abbrev worship107 (reversed herd : Bool) := reversed != herd

theorem textualCase (h : Bool) :
    ((words.drop 0).take 7 = ["ואיפוך", "אנא", "מן", "הבהמה", "להוציא", "את", "הנעבד"]) ∧
    (worship107 true h = !worship107 false h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (r : Bool) :
    ((words.drop 7).take 5 = ["מן", "הבקר", "להוציא", "רובע", "ונרבע"]) ∧
    (worship107 r true ≠ worship107 r false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ReversingTheAnimalExclusions
