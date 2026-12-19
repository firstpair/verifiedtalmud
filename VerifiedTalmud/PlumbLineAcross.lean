import VerifiedTalmud.Catalog
/-! 58b:1. Descends. Measures properly. -/
namespace Talmud.PlumbLineAcross
open Catalog

def words : List String := ["אבל", "חוט", "המשקולת", "יורד", "כנגדו", "מודדו", "מדידה", "יפה"]

abbrev measure4015 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["אבל", "חוט", "המשקולת", "יורד", "כנגדו"]) ∧
    (measure4015 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 3 = ["מודדו", "מדידה", "יפה"]) ∧
    (measure4015 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PlumbLineAcross
