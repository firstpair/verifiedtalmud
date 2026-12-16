import VerifiedTalmud.Catalog
/-! 59b:5. The mishnah lists gleanings, forgotten produce and the field corner for poor gentile gatherers. Preserve the Hebrew prefixes in the list. One concluding appeal to peaceful relations governs all three. The test checks inclusion in this instruction, without deciding independent ownership rights. -/
namespace Talmud.ThreeHarvestGiftsAndPeace
open Catalog

def words : List String := ["אין", "ממחין", "ביד", "עניי", "עובדי", "כוכבים", "בלקט", "שכחה", "ופאה", "מפני", "דרכי", "שלום:"]

abbrev gifts154 := (words.drop 6).take 3
abbrev protected154 (gift : String) := gifts154.contains gift

theorem textualCase  :
    ((words.drop 0).take 6 = ["אין", "ממחין", "ביד", "עניי", "עובדי", "כוכבים"] ∧
     (words.drop 6).take 3 = ["בלקט", "שכחה", "ופאה"]) ∧
    (gifts154 = ["בלקט","שכחה","ופאה"] ∧ gifts154.Nodup) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 6).take 6 = ["בלקט", "שכחה", "ופאה", "מפני", "דרכי", "שלום:"]) ∧
    (protected154 "בלקט" = true ∧ protected154 "שכחה" = true ∧ protected154 "ופאה" = true ∧ words.drop 9 = ["מפני","דרכי","שלום:"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThreeHarvestGiftsAndPeace
