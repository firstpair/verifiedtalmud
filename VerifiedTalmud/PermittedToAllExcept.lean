import VerifiedTalmud.Catalog
/-! 85a:7–8. The flag says whether betrothal takes effect. Invalid. -/
namespace Talmud.PermittedToAllExcept
open Catalog

def paragraph7 : List String := ["מתני׳", "הרי", "את", "מותרת", "לכל", "אדם", "אלא", "לאבא", "ולאביך", "לאחי", "ולאחיך", "לעבד", "ולעובד", "כוכבים", "ולכל", "מי", "שאין", "לה", "עליו", "קדושין", "כשר"]
def paragraph8 : List String := ["הרי", "את", "מותרת", "לכל", "אדם", "אלא", "אלמנה", "לכהן", "גדול", "גרושה", "וחלוצה", "לכהן", "הדיוט", "ממזרת", "ונתינה", "לישראל", "בת", "ישראל", "לממזר", "ולנתין", "וכל", "מי", "שיש", "לה", "עליו", "קדושין", "אפילו", "בעבירה", "פסול:"]

def words : List String := paragraph7 ++ paragraph8
abbrev valid3920 (betrothalPossible : Bool) : Bool := !betrothalPossible

theorem textualCase  :
    ((words.drop 14).take 7 = ["ולכל", "מי", "שאין", "לה", "עליו", "קדושין", "כשר"]) ∧
    (valid3920 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 41).take 9 = ["וכל", "מי", "שיש", "לה", "עליו", "קדושין", "אפילו", "בעבירה", "פסול:"]) ∧
    (valid3920 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PermittedToAllExcept
