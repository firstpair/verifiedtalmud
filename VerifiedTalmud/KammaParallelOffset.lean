import VerifiedTalmud.Catalog
import VerifiedTalmud.RavaAndTheOffsetInTheTwoLists
/-! 35a:10. The shared block of 20 consecutive words with Ketubot 38a:3 includes the contrast of directions and the first monetary conclusion. The test uses the exact spellings. The immediately adjacent tokens differ on both sides of this alignment. The final five words still match, with the monetary conclusion reversed from the first list. -/
namespace Talmud.KammaParallelOffset
open Catalog

def words : List String := ["מה", "מכה", "בהמה", "לא", "חלקת", "בה", "בין", "שוגג", "בין", "מזיד", "בין", "מתכוון", "לשאין", "מתכוון", "בין", "דרך", "ירידה", "לדרך", "עלייה", "לפוטרו", "ממון", "אלא", "לחייבו", "ממון", "אף", "מכה", "אדם", "לא", "תחלוק", "בו", "בין", "שוגג", "למזיד", "בין", "מתכוון", "לשאין", "מתכוון", "בין", "דרך", "ירידה", "לדרך", "עלייה", "לחייבו", "ממון", "אלא", "לפוטרו", "ממון"]

def parallelText := RavaAndTheOffsetInTheTwoLists.paragraph3

theorem textualCase  :
    ((words.drop 15).take 4 = ["דרך", "ירידה", "לדרך", "עלייה"] ∧
     (words.drop 19).take 5 = ["לפוטרו", "ממון", "אלא", "לחייבו", "ממון"]) ∧
    ((words.drop 14).take 20 = (parallelText.drop 13).take 20 ∧ 34 ≤ words.length) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 11).take 1 = ["מתכוון"] ∧
     (words.drop 42).take 5 = ["לחייבו", "ממון", "אלא", "לפוטרו", "ממון"]) ∧
    (words[13]? ≠ parallelText[12]? ∧ words[34]? ≠ parallelText[33]? ∧ words.drop (words.length - 5) = parallelText.drop (parallelText.length - 5)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KammaParallelOffset
