import VerifiedTalmud.Catalog
/-! 65b:22. School. Case. -/
namespace Talmud.ShammaiThatCase
open Catalog

def words : List String := ["ובית", "שמאי", "ההוא"]

abbrev asked5407 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["ובית", "שמאי"]) ∧
    (asked5407 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 1 = ["ההוא"]) ∧
    (asked5407 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ShammaiThatCase
