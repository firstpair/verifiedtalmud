import VerifiedTalmud.Catalog
import VerifiedTalmud.RavaAndTheOffsetInTheTwoLists
/-! 79b:3. The shared block of 28 consecutive words with Ketubot 38a:3 includes the contrast of directions and the first monetary conclusion. The test uses the exact spellings. The immediately adjacent tokens differ on both sides of this alignment. The final five words still match, with the monetary conclusion reversed from the first list. -/
namespace Talmud.SanhedrinParallelOffset
open Catalog

def words : List String := ["מה", "מכה", "בהמה", "לא", "חלקת", "בה", "בין", "שוגג", "למזיד", "בין", "מתכוין", "לשאינו", "מתכוין", "בין", "דרך", "ירידה", "לדרך", "עלייה", "לפוטרו", "ממון", "אלא", "לחייבו", "ממון", "אף", "מכה", "אדם", "לא", "תחלוק", "בו", "בין", "שוגג", "למזיד", "בין", "מתכוין", "לשאין", "מתכוין", "בין", "דרך", "ירידה", "לדרך", "עלייה", "לחייבו", "ממון", "אלא", "לפוטרו", "ממון"]

def parallelText := RavaAndTheOffsetInTheTwoLists.paragraph3

theorem textualCase  :
    ((words.drop 14).take 4 = ["דרך", "ירידה", "לדרך", "עלייה"] ∧
     (words.drop 18).take 5 = ["לפוטרו", "ממון", "אלא", "לחייבו", "ממון"]) ∧
    ((words.drop 12).take 28 = (parallelText.drop 12).take 28 ∧ 40 ≤ words.length) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 1 = ["מתכוין"] ∧
     (words.drop 41).take 5 = ["לחייבו", "ממון", "אלא", "לפוטרו", "ממון"]) ∧
    (words[11]? ≠ parallelText[11]? ∧ words[40]? ≠ parallelText[40]? ∧ words.drop (words.length - 5) = parallelText.drop (parallelText.length - 5)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SanhedrinParallelOffset
