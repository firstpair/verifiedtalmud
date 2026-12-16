import VerifiedTalmud.Catalog
/-! 106b:12. The first sitter narrows the entrance. The second completes the closure. The pair records liability for the original trapping in chronological order. Once the entrance is blocked, remaining beside the first sitter merely maintains a continuous enclosure. As in the locked-house comparison, the deer never regained a way out. -/
namespace Talmud.WhoCompletedTheClosure
open Catalog

def words : List String := ["מתני׳", "ישב", "האחד", "על", "הפתח", "ולא", "מילאהו", "ישב", "השני", "ומילאהו", "השני", "חייב", "ישב", "הראשון", "על", "הפתח", "ומילאהו", "ובא", "השני", "וישב", "בצידו", "אף", "על", "פי", "שעמד", "הראשון", "והלך", "לו", "הראשון", "חייב", "והשני", "פטור", "הא", "למה", "זה", "דומה", "לנועל", "את", "ביתו", "לשומרו", "ונמצא", "צבי", "שמור", "בתוכו:"]

abbrev trap868 (firstCloses secondCompletes _firstLeavesLater : Bool) := (firstCloses, !firstCloses && secondCompletes)

theorem textualCase (leaves : Bool) :
    ((words.drop 1).take 11 = ["ישב", "האחד", "על", "הפתח", "ולא", "מילאהו", "ישב", "השני", "ומילאהו", "השני", "חייב"]) ∧
    (trap868 false true leaves = (false,true)) := by
  refine ⟨by decide, ?_⟩
  cases leaves <;> decide

theorem consequence (second leaves : Bool) :
    ((words.drop 12).take 5 = ["ישב", "הראשון", "על", "הפתח", "ומילאהו"] ∧
     (words.drop 21).take 11 = ["אף", "על", "פי", "שעמד", "הראשון", "והלך", "לו", "הראשון", "חייב", "והשני", "פטור"]) ∧
    (trap868 true second leaves = (true,false) ∧ trap868 true second leaves = trap868 true second (!leaves)) := by
  refine ⟨by decide, ?_⟩
  cases second <;> cases leaves <;> decide

end Talmud.WhoCompletedTheClosure
