import VerifiedTalmud.Catalog
/-! 61a:1. The flag says whether they come from the small city. Through all of a large city. -/
namespace Talmud.SmallCityInALargeOne
open Catalog

def words : List String := ["ואין", "אנשי", "עיר", "קטנה", "מהלכין", "את", "כל", "עיר", "גדולה"]

abbrev wholeCity2847 (fromSmall : Bool) : Bool := !fromSmall

theorem textualCase  :
    ((words.drop 0).take 4 = ["ואין", "אנשי", "עיר", "קטנה"]) ∧
    (wholeCity2847 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 4).take 5 = ["מהלכין", "את", "כל", "עיר", "גדולה"]) ∧
    (wholeCity2847 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SmallCityInALargeOne
