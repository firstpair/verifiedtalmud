import VerifiedTalmud.Catalog
/-! 44b:20. The fields record nourishment and healing as textual classifications. The second baraita includes cabbage among remedies. The word also resolves the apparent exclusion. These are categories used in the passage. -/
namespace Talmud.AlsoForNourishment
open Catalog

def words : List String := ["כרוב", "למזון", "ותרדין", "לרפואה", "כרוב", "למזון", "אין", "ולרפואה", "לא", "והא", "תניא", "ששה", "דברים", "מרפאין", "את", "החולה", "מחליו", "ורפואתן", "רפואה", "ואלו", "הן", "כרוב", "ותרדין", "ומי", "סיסין", "דבש", "וקיבה", "והרת", "ויותרת", "הכבד", "אלא", "אימא", "כרוב", "אף", "למזון"]

abbrev cabbage395 (exclusive : Bool) := (true,!exclusive)

theorem textualCase  :
    ((words.drop 4).take 5 = ["כרוב", "למזון", "אין", "ולרפואה", "לא"] ∧
     (words.drop 9).take 8 = ["והא", "תניא", "ששה", "דברים", "מרפאין", "את", "החולה", "מחליו"] ∧
     (words.drop 19).take 4 = ["ואלו", "הן", "כרוב", "ותרדין"]) ∧
    ((cabbage395 true).2 ≠ true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (e : Bool) :
    ((words.drop 30).take 5 = ["אלא", "אימא", "כרוב", "אף", "למזון"]) ∧
    (cabbage395 e = (true,true) ↔ e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.AlsoForNourishment
