import VerifiedTalmud.Catalog
/-! 33b:4–5. The first flag marks the second reason, the second flag the instruction “all of you.” On the first reason the remaining agents cannot write and give once one is cancelled. The tanna is cited only by an abbreviation. What was done before ten needs ten to undo, whatever the instruction. -/
namespace Talmud.CancellingBeforeAllOfYou
open Catalog

def paragraph4 : List String := ["איבעיא", "להו", "כולכם", "מהו", "טעמא", "דרשב\"ג", "משום", "דקסבר", "עדות", "שבטלה", "מקצתה", "בטלה", "כולה", "והני", "כיון", "דאמר", "להו", "כולכם", "לא", "מצו", "כתבי", "ויהבי"]
def paragraph5 : List String := ["או", "דלמא", "טעמא", "דרשב\"ג", "משום", "דקסבר", "כל", "מלתא", "דמתעבדא", "באפי", "בי", "עשרה", "צריכא", "בי", "עשרה", "למישלפה", "והילכך", "אפילו", "כולכם", "נמי"]

def words : List String := paragraph4 ++ paragraph5
abbrev beforeAll (tenReason saidAll : Bool) := tenReason || !saidAll

theorem textualCase (s : Bool) :
    ((words.drop 8).take 5 = ["עדות", "שבטלה", "מקצתה", "בטלה", "כולה"] ∧
     (words.drop 18).take 4 = ["לא", "מצו", "כתבי", "ויהבי"]) ∧
    (beforeAll false s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (s : Bool) :
    ((words.drop 34).take 4 = ["צריכא", "בי", "עשרה", "למישלפה"] ∧
     (words.drop 38).take 4 = ["והילכך", "אפילו", "כולכם", "נמי"]) ∧
    (beforeAll true s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.CancellingBeforeAllOfYou
