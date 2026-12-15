import VerifiedTalmud.Catalog
/-! 65a:9–10. The first flag marks an agent sent by her father, the second that the bill reached her. A minor cannot appoint an agent, so until the bill reaches her he may retract. A father can receive for his minor daughter, so once the agent receives it the husband can no longer retract. -/
namespace Talmud.MinorCannotAppointAnAgent
open Catalog

def paragraph9 : List String := ["מתני׳", "קטנה", "שאמרה", "התקבל", "לי", "גיטי", "אינו", "גט", "עד", "שיגיע", "גט", "לידה", "לפיכך", "אם", "רצה", "הבעל", "לחזור", "יחזור", "שאין", "קטן", "עושה", "שליח"]
def paragraph10 : List String := ["ואם", "אמר", "לו", "אביה", "צא", "והתקבל", "לבתי", "גיטה", "אם", "רצה", "לחזור", "לא", "יחזור"]

def words : List String := paragraph9 ++ paragraph10
abbrev mayRetract (fatherAppointed reachedHer : Bool) : Bool := !fatherAppointed && !reachedHer

theorem textualCase (r : Bool) :
    ((words.drop 13).take 5 = ["אם", "רצה", "הבעל", "לחזור", "יחזור"]) ∧
    (mayRetract false r = !r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    ((words.drop 30).take 5 = ["אם", "רצה", "לחזור", "לא", "יחזור"]) ∧
    (mayRetract true r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.MinorCannotAppointAnAgent
