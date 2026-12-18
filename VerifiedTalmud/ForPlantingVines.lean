import VerifiedTalmud.Catalog
/-! 19a:1. The flag says whether it becomes a vineyard (Micah 1:6). A vineyard benefits all around. -/
namespace Talmud.ForPlantingVines
open Catalog

def words : List String := ["למטעי", "כרם"]

abbrev benefit2512 (vineyard : Bool) : Bool := vineyard

theorem textualCase  :
    ((words.drop 0).take 1 = ["למטעי"]) ∧
    (benefit2512 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 1 = ["כרם"]) ∧
    (benefit2512 true = true ∧ benefit2512 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ForPlantingVines
