import VerifiedTalmud.Catalog
/-! 36a:15. The flag says whether it becomes profane tomorrow. Not a valid eiruv. -/
namespace Talmud.ConsecratedTodayProfaneTomorrow
open Catalog

def words : List String := ["היום", "קדש", "ולמחר", "חול", "ואמר", "עירבו", "לי", "בזה", "מהו", "א\"ל", "אין", "עירובו", "עירוב", "מאי", "שנא"]

abbrev valid2998 (profaneTomorrow : Bool) : Bool := false

theorem textualCase  :
    ((words.drop 0).take 9 = ["היום", "קדש", "ולמחר", "חול", "ואמר", "עירבו", "לי", "בזה", "מהו"]) ∧
    (valid2998 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 4 = ["א\"ל", "אין", "עירובו", "עירוב"]) ∧
    (valid2998 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ConsecratedTodayProfaneTomorrow
