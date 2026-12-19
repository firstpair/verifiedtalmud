import VerifiedTalmud.Catalog
/-! 3b:1. Hold. Not adjacent. -/
namespace Talmud.NotAttachAdjacent
open Catalog

def words : List String := ["ורבנן", "סברי", "לא", "מתפיס", "איניש", "במידי", "דסמיך", "ליה"]

abbrev attaches5487 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 2 = ["ורבנן", "סברי"]) ∧
    (attaches5487 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 6 = ["לא", "מתפיס", "איניש", "במידי", "דסמיך", "ליה"]) ∧
    (attaches5487 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NotAttachAdjacent
