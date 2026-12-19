import VerifiedTalmud.Catalog
/-! 89a:16. Asked. Of what. -/
namespace Talmud.FirstOfWhat
open Catalog

def words : List String := ["ואלא", "הך", "קמייתא", "דמאי"]

abbrev asked5131 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["ואלא"]) ∧
    (asked5131 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 3 = ["הך", "קמייתא", "דמאי"]) ∧
    (asked5131 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FirstOfWhat
