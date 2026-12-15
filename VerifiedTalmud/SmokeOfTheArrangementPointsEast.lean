import VerifiedTalmud.Catalog
/-! 21b:11. When the smoke of the arrangement leaned east all rejoiced; flags: it leaned east, it leaned west. Leaning west, all were saddened. -/
namespace Talmud.SmokeOfTheArrangementPointsEast
open Catalog

def words : List String := ["נטה", "כלפי", "מזרח", "הכל", "שמחין", "כלפי", "מערב", "הכל", "עצבין", "דאזיל", "ואתי", "כדיקלי", "ואבדורי", "לא", "הוה", "מיבדר"]

abbrev joyful (towardEast towardWest : Bool) : Bool := towardEast && !towardWest

theorem textualCase (a : Bool) :
    ((words.drop 0).take 5 = ["נטה", "כלפי", "מזרח", "הכל", "שמחין"]) ∧
    (joyful a false = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    ((words.drop 5).take 4 = ["כלפי", "מערב", "הכל", "עצבין"]) ∧
    (joyful false true = false ∧ joyful true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SmokeOfTheArrangementPointsEast
