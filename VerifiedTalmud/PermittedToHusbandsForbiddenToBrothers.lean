import VerifiedTalmud.Catalog
/-! 84a:6–7. The flags record that the brother is High Priest and that the wife is a widow. The flags record that the brother is a mamzer and that the wife is an Israelite woman. -/
namespace Talmud.PermittedToHusbandsForbiddenToBrothers
open Catalog

def paragraph6 : List String := ["ואלו", "מותרות", "לבעליהן", "ואסורות", "ליבמיהן", "כהן", "הדיוט", "שנשא", "את", "האלמנה", "ויש", "לו", "אח", "כ\"ג", "חלל", "שנשא", "כשרה", "ויש", "לו", "אח", "כשר"]
def paragraph7 : List String := ["ישראל", "שנשא", "בת", "ישראל", "ויש", "לו", "אח", "ממזר", "ממזר", "שנשא", "ממזרת", "ויש", "לו", "אח", "ישראל", "מותרות", "לבעליהן", "ואסורות", "ליבמיהן"]

def words : List String := paragraph6 ++ paragraph7
abbrev forbiddenToYavam (brotherHighPriest wifeWidow : Bool) := brotherHighPriest && wifeWidow
abbrev forbiddenMamzer (brotherMamzer wifeIsraelite : Bool) := brotherMamzer && wifeIsraelite

theorem textualCase (w : Bool) :
    ((words.drop 5).take 8 = ["כהן", "הדיוט", "שנשא", "את", "האלמנה", "ויש", "לו", "אח"]) ∧
    (forbiddenToYavam true true = true ∧ forbiddenToYavam false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (b : Bool) :
    ((words.drop 21).take 8 = ["ישראל", "שנשא", "בת", "ישראל", "ויש", "לו", "אח", "ממזר"]) ∧
    (forbiddenMamzer true true = true ∧ forbiddenMamzer b false = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.PermittedToHusbandsForbiddenToBrothers
