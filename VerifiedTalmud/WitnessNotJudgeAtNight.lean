import VerifiedTalmud.Catalog
/-! 114a:1. Write. Witness. -/
namespace Talmud.WitnessNotJudgeAtNight
open Catalog

def words : List String := ["אבל", "בלילה", "אפילו", "שלשה", "כותבין", "ואין", "עושין", "דין", "מאי", "טעמא", "דהוו", "להו", "עדים", "ואין", "עד", "נעשה", "דיין", "אמר", "ליה", "אין", "הכי", "נמי", "קאמינא:"]

abbrev judge5651 : Bool := false

theorem textualCase  :
    ((words.drop 0).take 8 = ["אבל", "בלילה", "אפילו", "שלשה", "כותבין", "ואין", "עושין", "דין"]) ∧
    (judge5651 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 4 = ["ואין", "עד", "נעשה", "דיין"]) ∧
    (judge5651 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WitnessNotJudgeAtNight
