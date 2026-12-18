import VerifiedTalmud.Catalog
/-! 12b:10. The flag says whether water was placed first. To mix them. -/
namespace Talmud.WaterFirstThenAshes
open Catalog

def words : List String := ["ותנא", "דידן", "מאי", "טעמא", "אמר", "לך", "לך", "סיפיה", "דקרא", "דוקא", "ונתן", "עליו", "לערבן"]

abbrev valid3118 (waterFirst : Bool) : Bool := waterFirst

theorem textualCase  :
    ((words.drop 6).take 4 = ["לך", "סיפיה", "דקרא", "דוקא"]) ∧
    (valid3118 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 3 = ["ונתן", "עליו", "לערבן"]) ∧
    (valid3118 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WaterFirstThenAshes
