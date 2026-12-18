import VerifiedTalmud.Catalog
/-! 112a:1. Twenty-two parasangs. Six wide: 132 square parasangs. -/
namespace Talmud.TwentyTwoBySix
open Catalog

def words : List String := ["והויא", "כמבי", "מיכסי", "עד", "אקרא", "דתולבנקי", "כ\"ב", "פרסי", "אורכא", "ופותיא", "שיתא", "פרסי"]

abbrev area2531 : Nat := 22 * 6

theorem textualCase  :
    ((words.drop 3).take 6 = ["עד", "אקרא", "דתולבנקי", "כ\"ב", "פרסי", "אורכא"]) ∧
    (area2531 / 6 = 22) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 9).take 3 = ["ופותיא", "שיתא", "פרסי"]) ∧
    (area2531 = 132) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwentyTwoBySix
