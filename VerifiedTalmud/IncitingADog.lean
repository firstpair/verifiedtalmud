import VerifiedTalmud.Catalog
/-! 24b:8. The flag says whether it is the inciter. Even the inciter. -/
namespace Talmud.IncitingADog
open Catalog

def words : List String := ["ת\"ש", "שיסה", "בו", "את", "הכלב", "שיסה", "בו", "נחש", "פטור", "מאי", "לאו", "פטור", "משסה", "וחייב", "בעל", "כלב", "לא", "אימא", "פטור", "אף", "משסה"]

abbrev exempt3317 (inciter : Bool) : Bool := true

theorem textualCase  :
    ((words.drop 1).take 8 = ["שיסה", "בו", "את", "הכלב", "שיסה", "בו", "נחש", "פטור"]) ∧
    (exempt3317 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 4 = ["אימא", "פטור", "אף", "משסה"]) ∧
    (exempt3317 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IncitingADog
