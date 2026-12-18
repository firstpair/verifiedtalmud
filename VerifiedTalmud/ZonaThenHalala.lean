import VerifiedTalmud.Catalog
/-! 78a:1. The flag says whether it is the second act. She becomes a ḥalala. -/
namespace Talmud.ZonaThenHalala
open Catalog

def words : List String := ["זונה", "משוי", "לה", "חללה", "לא", "משוי", "לה", "חזר", "ובא", "עליה", "עשאה", "חללה"]

abbrev halala3095 (second : Bool) : Bool := second

theorem textualCase  :
    ((words.drop 0).take 7 = ["זונה", "משוי", "לה", "חללה", "לא", "משוי", "לה"]) ∧
    (halala3095 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 5 = ["חזר", "ובא", "עליה", "עשאה", "חללה"]) ∧
    (halala3095 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ZonaThenHalala
