import VerifiedTalmud.Catalog
/-! 89a:1. Torah law. Deficient. -/
namespace Talmud.UpperKnotDeficient
open Catalog

def words : List String := ["דקשר", "העליון", "דאורייתא", "גרוע", "ועומד"]

abbrev deficient3566 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["דקשר", "העליון"]) ∧
    (deficient3566 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 3 = ["דאורייתא", "גרוע", "ועומד"]) ∧
    (deficient3566 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UpperKnotDeficient
