import VerifiedTalmud.Catalog
/-! 87b:1. The leveled one. The High Priest’s griddle cakes. -/
namespace Talmud.LevelMeasureForGriddleCakes
open Catalog

def words : List String := ["מחוק", "שבו", "היה", "מודד", "לחביתי", "כהן", "גדול"]

abbrev leveled3533 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["מחוק", "שבו", "היה", "מודד"]) ∧
    (leveled3533 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 3 = ["לחביתי", "כהן", "גדול"]) ∧
    (leveled3533 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LevelMeasureForGriddleCakes
