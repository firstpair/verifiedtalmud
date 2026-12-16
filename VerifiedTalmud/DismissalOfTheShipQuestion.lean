import VerifiedTalmud.Catalog
/-! 11b:3. The first field records criticism of the questioner after the ship objection. The comparison to someone who has not learned the teaching leaves the courtyard question unanswered here. -/
namespace Talmud.DismissalOfTheShipQuestion
open Catalog

def words : List String := ["אמר", "ליה", "דמי", "האי", "מרבנן", "כדלא", "גמרי", "אינשי", "שמעתא"]

abbrev response506 (criticizes answers : Bool) := (criticizes, answers)
abbrev reply506 := response506 true false

theorem textualCase  :
    ((words.drop 2).take 3 = ["דמי", "האי", "מרבנן"]) ∧
    (reply506.1 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 4 = ["כדלא", "גמרי", "אינשי", "שמעתא"]) ∧
    (reply506.2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DismissalOfTheShipQuestion
