import VerifiedTalmud.Catalog
/-! 52b:1. Seven are listed. He lists seven; six are relevant. -/
namespace Talmud.SevenListedSixRelevant
open Catalog

def words : List String := ["ואי", "ס\"ד", "או", "שדרה", "או", "גולגולת", "הני", "שבעה", "הויין", "כי", "קתני", "(סימן", "יחיד", "שהוא", "גילח", "ואחד)"]

abbrev listed3016 : Nat := 7

theorem textualCase  :
    ((words.drop 0).take 9 = ["ואי", "ס\"ד", "או", "שדרה", "או", "גולגולת", "הני", "שבעה", "הויין"]) ∧
    (listed3016 = 7) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 2 = ["כי", "קתני"]) ∧
    (listed3016 - 1 = 6) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SevenListedSixRelevant
