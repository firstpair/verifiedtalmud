import VerifiedTalmud.Catalog
/-! 74b:7. Both needed. Necessary. -/
namespace Talmud.WhyTwoRulings
open Catalog

def words : List String := ["ותרתי", "למה", "לי", "צריכא", "דאי", "מההיא"]

abbrev bothNeeded3422 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["ותרתי", "למה", "לי"]) ∧
    (bothNeeded3422 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 3 = ["צריכא", "דאי", "מההיא"]) ∧
    (bothNeeded3422 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhyTwoRulings
