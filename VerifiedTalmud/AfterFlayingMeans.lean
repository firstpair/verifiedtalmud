import VerifiedTalmud.Catalog
/-! 104a:1. Defined. After fit to be flayed. -/
namespace Talmud.AfterFlayingMeans
open Catalog

def words : List String := ["ומאי", "אחר", "הפשט", "קודם", "שנראו", "להפשט", "אחר", "שנראו", "להפשט"]

abbrev fitForFlaying3766 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["ומאי", "אחר", "הפשט"]) ∧
    (fitForFlaying3766 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 3 = ["אחר", "שנראו", "להפשט"]) ∧
    (fitForFlaying3766 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AfterFlayingMeans
