import VerifiedTalmud.Catalog
/-! 91a:1. The flag says whether the produce stays within one province. Permitted. -/
namespace Talmud.ProvinceToProvince
open Catalog

def words : List String := ["מהיפרכיא", "להיפרכיא"]

abbrev forbiddenExport2488 (sameProvince : Bool) : Bool := !sameProvince

theorem textualCase  :
    ((words.drop 0).take 1 = ["מהיפרכיא"]) ∧
    (forbiddenExport2488 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["להיפרכיא"]) ∧
    (forbiddenExport2488 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ProvinceToProvince
