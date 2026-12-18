import VerifiedTalmud.Catalog
/-! 71a:1. The flag says whether the produce is out of season. Produce. -/
namespace Talmud.AskedAboutProduce
open Catalog

def words : List String := ["אלא", "בפירי:"]

abbrev tested3176 (offSeason : Bool) : Bool := offSeason

theorem textualCase  :
    ((words.drop 0).take 1 = ["אלא"]) ∧
    (tested3176 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["בפירי:"]) ∧
    (tested3176 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AskedAboutProduce
