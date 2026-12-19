import VerifiedTalmud.Catalog
/-! 22a:7. Not eaten. For fertilizer. -/
namespace Talmud.BloodSoldForFertilizer
open Catalog

def words : List String := ["והרי", "דם", "דרחמנא", "אמר", "(ויקרא", "יז,", "יב)", "כל", "נפש", "מכם", "לא", "תאכל", "דם", "ותנן", "אלו", "ואלו", "מתערבין", "באמה", "ויוצאין", "לנחל", "קדרון", "ונמכרין", "לגננין", "לזבל", "ומועלין", "בו"]

abbrev benefit4461 : Bool := true

theorem textualCase  :
    ((words.drop 7).take 6 = ["כל", "נפש", "מכם", "לא", "תאכל", "דם"]) ∧
    (benefit4461 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 21).take 5 = ["ונמכרין", "לגננין", "לזבל", "ומועלין", "בו"]) ∧
    (benefit4461 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BloodSoldForFertilizer
