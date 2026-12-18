import VerifiedTalmud.Catalog
/-! 17a:18. Each adds a category. The Gemara asks. -/
namespace Talmud.FlockThreshingFloorWinepress
open Catalog

def words : List String := ["וצריכא", "דאי", "כתב", "רחמנא", "צאן", "הוה", "אמינא", "בעלי", "חיים", "אין", "גידולי", "קרקע", "לא", "כתב", "רחמנא", "גורן", "ואי", "כתב", "גורן", "הוה", "אמינא", "גידולי", "קרקע", "אין", "בעלי", "חיים", "לא", "כתב", "רחמנא", "צאן", "יקב", "למה", "לי"]

abbrev categories2960 : List String := ["animals","produce of the ground"]

theorem textualCase  :
    ((words.drop 1).take 12 = ["דאי", "כתב", "רחמנא", "צאן", "הוה", "אמינא", "בעלי", "חיים", "אין", "גידולי", "קרקע", "לא"]) ∧
    (categories2960.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 30).take 3 = ["יקב", "למה", "לי"]) ∧
    (categories2960.head? = some "animals") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FlockThreshingFloorWinepress
