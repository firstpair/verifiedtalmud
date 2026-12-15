import VerifiedTalmud.Catalog
/-! 41b:15. Extract the paired formulations. The first associates piggul with liability and the second reports invalidity without that liability. Code each as invalid, including piggul, and use the explicit affirmative and negative forms as liability flags. The two records disagree despite shared invalidity. -/
namespace Talmud.ParallelClausesOnInvalidityAndKaret
open Catalog

def words : List String := ["איידי", "דתנא", "רישא", "פיגול", "וחייבין", "עליו", "כרת", "תנא", "נמי", "סיפא", "פסול", "ואין", "בו", "כרת:"]

abbrev after69 (x : String) := (words.drop (words.idxOf x + 1)).take 4

theorem textualCase  :
    ((words.drop 2).take 5 = ["רישא", "פיגול", "וחייבין", "עליו", "כרת"] ∧
     (words.drop 9).take 5 = ["סיפא", "פסול", "ואין", "בו", "כרת:"]) ∧
    (after69 "רישא" = ["פיגול","וחייבין","עליו","כרת"] ∧ after69 "סיפא" = ["פסול","ואין","בו","כרת:"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 0).take 3 = ["איידי", "דתנא", "רישא"] ∧
     (words.drop 7).take 3 = ["תנא", "נמי", "סיפא"]) ∧
    ((true, (after69 "רישא").contains "וחייבין") ≠ (true, (after69 "סיפא").contains "וחייבין") ∧ (after69 "סיפא").contains "ואין" = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ParallelClausesOnInvalidityAndKaret
