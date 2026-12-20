import VerifiedTalmud.Catalog
/-! 27a:24. Assume other return requirements are met. Both proposals recognize qualifying marks for the financial case exemplified by a lost garment. The continuation tests a divorce document. On the proposed distinction an enactment limited to money cannot by itself authorize a return affecting marital status. This models the opening question. -/
namespace Talmud.DistinguishingMarksAcrossTwoDomains
open Catalog

def words : List String := ["איבעיא", "להו", "סימנין", "דאורייתא", "או", "דרבנן", "מאי", "נפקא", "מינה"]
def context27ap3 : List String := ["מתני׳", "אף", "השמלה", "היתה", "בכלל", "כל", "אלו", "ולמה", "יצאת", "להקיש", "אליה", "לומר", "לך", "מה", "שמלה", "מיוחדת", "שיש", "בה", "סימנין", "ויש", "לה", "תובעין", "אף", "כל", "דבר", "שיש", "בו", "סימנין", "ויש", "לו", "תובעים", "חייב", "להכריז:"]
def context27bp1 : List String := ["לאהדורי", "גט", "אשה", "בסימנים", "אי", "אמרת", "דאוריית'", "מהדרינן", "ואי", "אמרת", "דרבנן", "כי", "עבוד", "רבנן", "תקנתא", "בממונא", "אבל", "באיסורא", "לא", "עבוד", "רבנן", "תקנתא"]


def byMark (torah financial qualified : Bool) := qualified && (financial || torah)

theorem ordinary (mark : Bool) :
    ((context27ap3.drop 13).take 9 = ["מה", "שמלה", "מיוחדת", "שיש", "בה", "סימנין", "ויש", "לה", "תובעין"] ∧
     (words.drop 0).take 6 = ["איבעיא", "להו", "סימנין", "דאורייתא", "או", "דרבנן"]) ∧
    (byMark true true mark = byMark false true mark ∧ byMark true true mark = mark) := by
  refine ⟨by decide, ?_⟩
  cases mark <;> decide

theorem divorce (money mark : Bool) :
    ((context27bp1.drop 0).take 4 = ["לאהדורי", "גט", "אשה", "בסימנים"] ∧
     (context27bp1.drop 15).take 7 = ["בממונא", "אבל", "באיסורא", "לא", "עבוד", "רבנן", "תקנתא"] ∧
     (words.drop 2).take 7 = ["סימנין", "דאורייתא", "או", "דרבנן", "מאי", "נפקא", "מינה"]) ∧
    (byMark true money mark ≠ byMark false money mark ↔ mark = true ∧ money = false) := by
  refine ⟨by decide, ?_⟩
  cases money <;> cases mark <;> decide

end Talmud.DistinguishingMarksAcrossTwoDomains
