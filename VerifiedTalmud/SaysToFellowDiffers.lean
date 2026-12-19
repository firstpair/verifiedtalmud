import VerifiedTalmud.Catalog
/-! 58b:15. Here. To fellow. -/
namespace Talmud.SaysToFellowDiffers
open Catalog

def words : List String := ["מאי", "שנא", "הכא", "דקתני", "האומר", "לחבירו"]

abbrev asked5614 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["מאי", "שנא", "הכא"]) ∧
    (asked5614 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 3 = ["דקתני", "האומר", "לחבירו"]) ∧
    (asked5614 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SaysToFellowDiffers
