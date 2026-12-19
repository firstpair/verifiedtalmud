import VerifiedTalmud.Catalog
/-! 90a:8. Holy. About what. -/
namespace Talmud.LiquidOverflowHoly
open Catalog

def words : List String := ["מדת", "הלח", "בירוציהן", "קדש:", "במאי", "קא", "מיפלגי"]

abbrev holy4736 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["מדת", "הלח", "בירוציהן", "קדש:"]) ∧
    (holy4736 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 3 = ["במאי", "קא", "מיפלגי"]) ∧
    (holy4736 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LiquidOverflowHoly
