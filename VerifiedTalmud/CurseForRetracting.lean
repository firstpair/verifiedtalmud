import VerifiedTalmud.Catalog
/-! 47b:16–17. The flag says whether money acquires movables. The Gemara asks. -/
namespace Talmud.CurseForRetracting
open Catalog

def paragraph16 : List String := ["תנן", "אבל", "אמרו", "מי", "שפרע", "מדור", "המבול", "הוא", "עתיד", "ליפרע", "ממי", "שאינו", "עומד", "בדיבורו", "אי", "אמרת", "בשלמא", "מעות", "קונות", "משום", "הכי", "קאי", "באבל", "אלא", "אי", "אמרת", "מעות", "אינן", "קונות", "אמאי", "קאי", "באבל", "משום", "דברים"]
def paragraph17 : List String := ["ובדברים", "מי", "קאי", "באבל", "והתניא"]

def words : List String := paragraph16 ++ paragraph17
abbrev cursed3325 (moneyAcquires : Bool) : Bool := moneyAcquires

theorem textualCase  :
    ((words.drop 3).take 11 = ["מי", "שפרע", "מדור", "המבול", "הוא", "עתיד", "ליפרע", "ממי", "שאינו", "עומד", "בדיבורו"]) ∧
    (cursed3325 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 34).take 4 = ["ובדברים", "מי", "קאי", "באבל"]) ∧
    (cursed3325 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CurseForRetracting
