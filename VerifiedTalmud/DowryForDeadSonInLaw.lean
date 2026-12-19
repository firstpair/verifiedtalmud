import VerifiedTalmud.Catalog
/-! 66a:8. Can refuse. For your brother, not you. -/
namespace Talmud.DowryForDeadSonInLaw
open Catalog

def words : List String := ["מתני׳", "הפוסק", "מעות", "לחתנו", "ומת", "חתנו", "אמרו", "חכמים", "יכול", "הוא", "שיאמר", "לאחיך", "הייתי", "רוצה", "ליתן", "ולך", "אי", "אפשי", "ליתן"]

abbrev mustGive4203 : Bool := false

theorem textualCase  :
    ((words.drop 1).take 5 = ["הפוסק", "מעות", "לחתנו", "ומת", "חתנו"]) ∧
    (mustGive4203 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 8 = ["לאחיך", "הייתי", "רוצה", "ליתן", "ולך", "אי", "אפשי", "ליתן"]) ∧
    (mustGive4203 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DowryForDeadSonInLaw
