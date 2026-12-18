import VerifiedTalmud.Catalog
/-! 51a:1. The flag says whether it is like the daily offering. The daily meal offering. -/
namespace Talmud.GriddleCakesLikeDailyOfferings
open Catalog

def words : List String := ["הרי", "היא", "כמנחת", "תמידין"]

abbrev overridesShabbat3159 (likeDaily : Bool) : Bool := likeDaily

theorem textualCase  :
    ((words.drop 0).take 2 = ["הרי", "היא"]) ∧
    (overridesShabbat3159 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 2 = ["כמנחת", "תמידין"]) ∧
    (overridesShabbat3159 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GriddleCakesLikeDailyOfferings
