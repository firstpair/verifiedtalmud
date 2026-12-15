import VerifiedTalmud.Catalog
/-! 33b:10. Take seven lamps in total. Characterize the possibilities under just these two constraints. The text considers six. Maximize the first batch subject to leaving a plural number of lamps. -/
namespace Talmud.MajorityFirstAndTwoLampsRemaining
open Catalog

def words : List String := ["מאי", "שנא", "דעביד", "הטבת", "חמש", "נרות", "ברישא", "נעביד", "הטבת", "שתי", "נרות", "ברישא", "כיון", "דאתחיל", "בהו", "עביד", "רוב'", "ונעביד", "שית", "אמר", "קרא", "(שמות", "ל,", "ז)", "בהיטיבו", "את", "הנרות", "יקטירנה", "ואין", "נרות", "פחותות", "משתים"]

abbrev splitAllowed (firstBatch : Nat) : Prop := 7 < 2 * firstBatch ∧ firstBatch + 2 ≤ 7

theorem textualCase (n : Nat) :
    ((words.drop 12).take 5 = ["כיון", "דאתחיל", "בהו", "עביד", "רוב'"] ∧
     (words.drop 28).take 4 = ["ואין", "נרות", "פחותות", "משתים"]) ∧
    (splitAllowed n ↔ n = 4 ∨ n = 5) := by
  refine ⟨by decide, ?_⟩
  unfold splitAllowed; omega

theorem consequence (n : Nat) :
    ((words.drop 17).take 2 = ["ונעביד", "שית"] ∧
     (words.drop 24).take 8 = ["בהיטיבו", "את", "הנרות", "יקטירנה", "ואין", "נרות", "פחותות", "משתים"]) ∧
    (splitAllowed 5 ∧ (splitAllowed n → n ≤ 5)) := by
  refine ⟨by decide, ?_⟩
  unfold splitAllowed; omega

end Talmud.MajorityFirstAndTwoLampsRemaining
