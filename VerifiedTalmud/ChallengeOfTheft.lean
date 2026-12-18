import VerifiedTalmud.Catalog
/-! 21b:11. A theft claim first. The first option. -/
namespace Talmud.ChallengeOfTheft
open Catalog

def words : List String := ["ערער", "דמאי", "אי", "ערער", "דגזלנותא"]

abbrev kinds3088 : List String := ["theft"]

theorem textualCase  :
    ((words.drop 0).take 2 = ["ערער", "דמאי"]) ∧
    (kinds3088.head? = some "theft") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 2).take 3 = ["אי", "ערער", "דגזלנותא"]) ∧
    (kinds3088.length = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ChallengeOfTheft
