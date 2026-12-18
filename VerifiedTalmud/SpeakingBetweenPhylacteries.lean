import VerifiedTalmud.Catalog
/-! 36a:4. The flag says whether he spoke. He returns from war. -/
namespace Talmud.SpeakingBetweenPhylacteries
open Catalog

def words : List String := ["תנא", "סח", "בין", "תפילה", "לתפילה", "עבירה", "היא", "בידו", "וחוזר", "עליה", "מערכי", "המלחמה"]

abbrev returns3435 (spoke : Bool) : Bool := spoke

theorem textualCase  :
    ((words.drop 0).take 8 = ["תנא", "סח", "בין", "תפילה", "לתפילה", "עבירה", "היא", "בידו"]) ∧
    (returns3435 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 4 = ["וחוזר", "עליה", "מערכי", "המלחמה"]) ∧
    (returns3435 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SpeakingBetweenPhylacteries
