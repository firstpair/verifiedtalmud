import VerifiedTalmud.Catalog
/-! 12a:20. A single view. The Rabbis’. -/
namespace Talmud.InterpretedAsTheRabbis
open Catalog

def words : List String := ["במאי", "אוקימתיה", "כרבנן"]

abbrev view2522 : String := "Rabbis"

theorem textualCase  :
    ((words.drop 0).take 2 = ["במאי", "אוקימתיה"]) ∧
    (view2522.length > 0) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 1 = ["כרבנן"]) ∧
    (view2522 = "Rabbis") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.InterpretedAsTheRabbis
