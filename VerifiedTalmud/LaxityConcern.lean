import VerifiedTalmud.Catalog
/-! 21b:12. Yes. Perhaps. -/
namespace Talmud.LaxityConcern
open Catalog

def words : List String := ["וניחוש", "דילמא", "אתי", "לאיתרשולי", "אמר", "ליה)"]

abbrev concern4716 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 1 = ["וניחוש"]) ∧
    (concern4716 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 1).take 3 = ["דילמא", "אתי", "לאיתרשולי"]) ∧
    (concern4716 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LaxityConcern
