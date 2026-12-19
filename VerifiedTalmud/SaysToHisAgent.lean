import VerifiedTalmud.Catalog
/-! 59a:1. Asked. To his agent. -/
namespace Talmud.SaysToHisAgent
open Catalog

def words : List String := ["ומאי", "שנא", "התם", "דקתני", "האומר", "לשלוחו"]

abbrev asked3813 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["ומאי", "שנא", "התם"]) ∧
    (asked3813 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 3 = ["דקתני", "האומר", "לשלוחו"]) ∧
    (asked3813 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SaysToHisAgent
