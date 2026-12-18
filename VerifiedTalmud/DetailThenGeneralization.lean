import VerifiedTalmud.Catalog
/-! 80a:15. The flag says whether the detail comes first. There are more kosher species than those listed. -/
namespace Talmud.DetailThenGeneralization
open Catalog

def words : List String := ["פרט", "וכלל", "נעשה", "כלל", "מוסף", "על", "הפרט", "איכא", "טובא"]

abbrev expands2506 (detailFirst : Bool) : Bool := detailFirst

theorem textualCase  :
    ((words.drop 0).take 7 = ["פרט", "וכלל", "נעשה", "כלל", "מוסף", "על", "הפרט"]) ∧
    (expands2506 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 2 = ["איכא", "טובא"]) ∧
    (expands2506 true = true ∧ expands2506 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DetailThenGeneralization
