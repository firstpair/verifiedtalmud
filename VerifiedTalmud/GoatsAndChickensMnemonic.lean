import VerifiedTalmud.Catalog
/-! 68b:4. Goats and chickens occupy the middle of the four cues. The final cue means we add. The label is separate from the sequence. -/
namespace Talmud.GoatsAndChickensMnemonic
open Catalog

def words : List String := ["(כמה", "עיזי", "ותרנגולין", "מעלין", "סימן)"]

abbrev cues515 := words.take 4

theorem textualCase  :
    ((words.drop 1).take 2 = ["עיזי", "ותרנגולין"]) ∧
    ((cues515.drop 1).take 2 = ["עיזי", "ותרנגולין"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 3).take 2 = ["מעלין", "סימן)"]) ∧
    (cues515.getLast? = some "מעלין" ∧ words.drop 4 = ["סימן)"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GoatsAndChickensMnemonic
