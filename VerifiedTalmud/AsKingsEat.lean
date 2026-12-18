import VerifiedTalmud.Catalog
/-! 91a:19. The flag says whether the eaters are priests. As kings eat. -/
namespace Talmud.AsKingsEat
open Catalog

def words : List String := ["ובכולן", "כהנים", "רשאין", "כו':", "מאי", "טעמא", "אמר", "קרא", "(במדבר", "יח,", "ח)", "למשחה", "לגדולה", "כדרך", "שהמלכים", "אוכלין:"]

abbrev anyManner2940 (priest : Bool) : Bool := priest

theorem textualCase  :
    ((words.drop 0).take 3 = ["ובכולן", "כהנים", "רשאין"]) ∧
    (anyManner2940 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 5 = ["למשחה", "לגדולה", "כדרך", "שהמלכים", "אוכלין:"]) ∧
    (anyManner2940 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AsKingsEat
