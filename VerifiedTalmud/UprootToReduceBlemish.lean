import VerifiedTalmud.Catalog
/-! 64a:1. Yes. Reduce the sacrilege. -/
namespace Talmud.UprootToReduceBlemish
open Catalog

def words : List String := ["אבל", "עוקרין", "עמו", "כדי", "למעוטי", "את", "התיפלה"]

abbrev uproot4086 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 3 = ["אבל", "עוקרין", "עמו"]) ∧
    (uproot4086 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 4 = ["כדי", "למעוטי", "את", "התיפלה"]) ∧
    (uproot4086 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UprootToReduceBlemish
