import VerifiedTalmud.Catalog
/-! 63b:1. Compare the single occurrence with the two that the opposing reading would need. Count loaves and wafers as one kind each. -/
namespace Talmud.OneOfferingTwoBreads
open Catalog

def words : List String := ["וכי", "נאמר", "קרבן", "קרבן", "שני", "פעמים", "והלא", "לא", "נאמר", "אלא", "קרבן", "אחד", "ונאמר", "בו", "חלות", "ורקיקין"]

theorem textualCase (said : Nat) :
    ((words.drop 6).take 6 = ["והלא", "לא", "נאמר", "אלא", "קרבן", "אחד"]) ∧
    (said = 1 → said < 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (l w : Nat) :
    ((words.drop 12).take 4 = ["ונאמר", "בו", "חלות", "ורקיקין"]) ∧
    (l = 1 → w = 1 → l + w = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.OneOfferingTwoBreads
