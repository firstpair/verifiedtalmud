import VerifiedTalmud.Catalog
/-! 42b:6. For the proposed outside wood case, the first coordinate is permission to benefit and the second the sacred status grounding liability in the argument. Assume only the two grounds the explanation distinguishes. The result does not classify wood from another source. -/
namespace Talmud.OutsideWoodAndTwoLevelsOfRestriction
open Catalog

def words : List String := ["דיקא", "נמי", "דקתני", "גבי", "הקדש", "לא", "נהנין", "ולא", "מועלין", "אי", "אמרת", "בשלמא", "דאייתי", "עצים", "מעלמא", "היינו", "דקתני", "גבי", "הקדש", "לא", "נהנין", "ולא", "מועלין", "לא", "נהנין", "מדרבנן", "ולא", "מועלין", "מדאורייתא", "דהא", "לא", "קדישי"]

abbrev outcome73 (rabbinic sacred : Bool) := (!rabbinic && !sacred, sacred)

theorem textualCase  :
    ((words.drop 12).take 3 = ["דאייתי", "עצים", "מעלמא"] ∧
     (words.drop 23).take 9 = ["לא", "נהנין", "מדרבנן", "ולא", "מועלין", "מדאורייתא", "דהא", "לא", "קדישי"]) ∧
    (outcome73 true false = (false,false)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r s : Bool) :
    ((words.drop 5).take 4 = ["לא", "נהנין", "ולא", "מועלין"] ∧
     (words.drop 23).take 3 = ["לא", "נהנין", "מדרבנן"]) ∧
    (outcome73 r s = (false,false) ↔ r = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases s <;> decide

end Talmud.OutsideWoodAndTwoLevelsOfRestriction
