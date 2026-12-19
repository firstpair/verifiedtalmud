import VerifiedTalmud.Catalog
/-! 96b:1. Asked. Asked. -/
namespace Talmud.BorrowerOrRenter
open Catalog

def words : List String := ["שואל", "הוי", "או", "שוכר", "הוי"]

abbrev asked4098 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 2 = ["שואל", "הוי"]) ∧
    (asked4098 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 3 = ["או", "שוכר", "הוי"]) ∧
    (asked4098 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BorrowerOrRenter
