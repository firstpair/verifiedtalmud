import VerifiedTalmud.Catalog
/-! 39a:8–9. Restrict this reconstruction to the fixed-cycle case with no examination. The three causes are treated alike. Compare the two time settings with independently chosen reasons for omission. -/
namespace Talmud.TheAppointedTimeAndTheMissedExamination
open Catalog

def paragraph8 : List String := ["הא", "מדקתני", "סיפא", "הגיע", "שעת", "וסתה", "ולא", "בדקה", "מכלל", "דבאשה", "שיש", "לה", "וסת", "עסקינן", "חסורי", "מחסרא", "והכי", "קתני", "כל", "י\"א", "בחזקת", "טהרה", "ושריא", "לבעלה", "ובימי", "נדה", "אסורה"]
def paragraph9 : List String := ["בד\"א", "באשה", "שאין", "לה", "וסת", "אבל", "יש", "לה", "וסת", "מותרת", "וצריכה", "בדיקה", "ישבה", "ולא", "בדקה", "שגגה", "נאנסה", "הזידה", "ולא", "בדקה", "טהורה", "הגיע", "שעת", "וסתה", "ולא", "בדקה", "טמאה"]

def words : List String := paragraph8 ++ paragraph9
inductive Cause62 where | oversight | constraint | intent deriving DecidableEq
open Cause62
abbrev impure62 (due : Bool) (_cause : Cause62) := due

theorem textualCase (c : Cause62) :
    ((words.drop 39).take 9 = ["ישבה", "ולא", "בדקה", "שגגה", "נאנסה", "הזידה", "ולא", "בדקה", "טהורה"]) ∧
    (impure62 false c = false) := by
  refine ⟨by decide, ?_⟩
  rfl

theorem consequence (d e : Bool) (a b : Cause62) :
    ((words.drop 48).take 6 = ["הגיע", "שעת", "וסתה", "ולא", "בדקה", "טמאה"]) ∧
    (impure62 d a ≠ impure62 e b ↔ d ≠ e) := by
  refine ⟨by decide, ?_⟩
  rfl

end Talmud.TheAppointedTimeAndTheMissedExamination
