import VerifiedTalmud.Catalog
/-! 62b:5. Wheat harvest. By place. -/
namespace Talmud.UntilTheHarvest
open Catalog

def words : List String := ["מתני׳", "עד", "הקציר", "עד", "שיתחיל", "העם", "לקצור", "קציר", "חטין", "אבל", "לא", "קציר", "שעורין", "הכל", "לפי", "מקום", "נדרו", "אם", "היה", "בהר", "בהר", "ואם", "היה", "בבקעה", "בבקעה"]

abbrev wheat4122 : Bool := true

theorem textualCase  :
    ((words.drop 3).take 6 = ["עד", "שיתחיל", "העם", "לקצור", "קציר", "חטין"]) ∧
    (wheat4122 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 4 = ["הכל", "לפי", "מקום", "נדרו"]) ∧
    (wheat4122 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UntilTheHarvest
