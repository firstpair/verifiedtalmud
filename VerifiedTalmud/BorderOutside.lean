import VerifiedTalmud.Catalog
/-! 61b:1. Yes. Outside. -/
namespace Talmud.BorderOutside
open Catalog

def words : List String := ["לא", "צריכא", "דאע\"ג", "דמצר", "ליה", "מצרי", "אבראי"]

abbrev needed5399 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["לא", "צריכא"]) ∧
    (needed5399 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 5 = ["דאע\"ג", "דמצר", "ליה", "מצרי", "אבראי"]) ∧
    (needed5399 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BorderOutside
