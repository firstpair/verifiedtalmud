import VerifiedTalmud.Catalog
/-! 43a:17–18. The first field records prohibition during the week containing the ninth of Av. The second field places permission for betrothal alone before that week. This removes the common premise of the inference. -/
namespace Talmud.MovingBetrothalBeforeTheWeek
open Catalog

def paragraph17 : List String := ["מאי", "היא", "דתנן", "שבת", "שחל", "תשעה", "באב", "בתוכה", "אסור", "לספר", "ולכבס", "ובחמישי", "מותר", "מפני", "כבוד", "השבת", "ותניא", "קודם", "הזמן", "הזה", "העם", "ממעטין", "בעסקיהם", "מלישא", "ומליתן", "מלבנות", "ולנטוע", "ומארסין", "אבל", "לא", "כונסין", "ואין", "עושין", "סעודת", "אירוסין"]
def paragraph18 : List String := ["כי", "תניא", "ההיא", "קודם", "דקודם", "(תניא)"]

def words : List String := paragraph17 ++ paragraph18
abbrev overlap366 (week thursday : Bool) := (week && !thursday, !week)

theorem textualCase  :
    ((words.drop 8).take 8 = ["אסור", "לספר", "ולכבס", "ובחמישי", "מותר", "מפני", "כבוד", "השבת"]) ∧
    ((overlap366 true false).1 = true ∧ (overlap366 true true).1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (w t : Bool) :
    ((words.drop 27).take 8 = ["ומארסין", "אבל", "לא", "כונסין", "ואין", "עושין", "סעודת", "אירוסין"] ∧
     (words.drop 35).take 6 = ["כי", "תניא", "ההיא", "קודם", "דקודם", "(תניא)"]) ∧
    (¬ ((overlap366 w t).1 = true ∧ (overlap366 w t).2 = true)) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases t <;> decide

end Talmud.MovingBetrothalBeforeTheWeek
