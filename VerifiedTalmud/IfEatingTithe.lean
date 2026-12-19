import VerifiedTalmud.Catalog
/-! 43b:17. Asked. Tithe. -/
namespace Talmud.IfEatingTithe
open Catalog

def words : List String := ["ואי", "באכילת", "מעשר"]

abbrev asked3798 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["ואי"]) ∧
    (asked3798 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 2 = ["באכילת", "מעשר"]) ∧
    (asked3798 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IfEatingTithe
