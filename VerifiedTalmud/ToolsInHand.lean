import VerifiedTalmud.Catalog
/-! 24b:1. The flag says whether tools are in hand. His tools in hand. -/
namespace Talmud.ToolsInHand
open Catalog

def words : List String := ["הכא", "נמי", "בשכלי", "אומנותו", "בידו"]

abbrev believed3734 (tools : Bool) : Bool := tools

theorem textualCase  :
    ((words.drop 0).take 2 = ["הכא", "נמי"]) ∧
    (believed3734 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 3 = ["בשכלי", "אומנותו", "בידו"]) ∧
    (believed3734 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ToolsInHand
