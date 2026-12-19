import VerifiedTalmud.Catalog
/-! 81a:1–2. The flag says which phrase; paid watchman. Unpaid. -/
namespace Talmud.FinishedRepairWatchman
open Catalog

def paragraph1 : List String := ["הא", "גמרתיו", "שומר", "שכר", "לא", "הא", "הבא", "מעות", "וטול", "את", "שלך", "שומר", "שכר"]
def paragraph2 : List String := ["אבל", "גמרתיו", "מאי", "שומר", "חנם", "אי", "הכי", "אדתני", "וכולן", "שאמרו", "טול", "את", "שלך", "והבא", "מעות", "שומר", "חנם", "נשמעינן", "גמרתיו", "וכ\"ש", "טול", "את", "שלך"]

def words : List String := paragraph1 ++ paragraph2
abbrev paid4385 (bringMoney : Bool) : Bool := bringMoney

theorem textualCase  :
    ((words.drop 6).take 7 = ["הבא", "מעות", "וטול", "את", "שלך", "שומר", "שכר"]) ∧
    (paid4385 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 5 = ["אבל", "גמרתיו", "מאי", "שומר", "חנם"]) ∧
    (paid4385 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FinishedRepairWatchman
