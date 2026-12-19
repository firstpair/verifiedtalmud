import VerifiedTalmud.Catalog
/-! 60b:1. The flag says whether it is daylight. Not until morning. -/
namespace Talmud.EnterAndLeaveByDaylight
open Catalog

def words : List String := ["לעולם", "יכנס", "אדם", "בכי", "טוב", "ויצא", "בכי", "טוב", "שנאמר", "(שמות", "יב,", "כב)", "ואתם", "לא", "תצאו", "איש", "מפתח", "ביתו", "עד", "בקר"]

abbrev goOut3516 (daylight : Bool) : Bool := daylight

theorem textualCase  :
    ((words.drop 0).take 8 = ["לעולם", "יכנס", "אדם", "בכי", "טוב", "ויצא", "בכי", "טוב"]) ∧
    (goOut3516 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 8 = ["ואתם", "לא", "תצאו", "איש", "מפתח", "ביתו", "עד", "בקר"]) ∧
    (goOut3516 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EnterAndLeaveByDaylight
