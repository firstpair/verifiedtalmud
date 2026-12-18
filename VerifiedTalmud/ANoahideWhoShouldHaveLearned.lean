import VerifiedTalmud.Catalog
/-! 92a:10. The flag says whether he should have learned the prohibition. He should have learned and did not. -/
namespace Talmud.ANoahideWhoShouldHaveLearned
open Catalog

def words : List String := ["מכאן", "לבן", "נח", "שנהרג", "שהיה", "לו", "ללמוד", "ולא", "למד:"]

abbrev liable2452 (shouldHaveLearned : Bool) : Bool := shouldHaveLearned

theorem textualCase  :
    ((words.drop 0).take 4 = ["מכאן", "לבן", "נח", "שנהרג"]) ∧
    (liable2452 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 5 = ["שהיה", "לו", "ללמוד", "ולא", "למד:"]) ∧
    (liable2452 true = true ∧ liable2452 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ANoahideWhoShouldHaveLearned
