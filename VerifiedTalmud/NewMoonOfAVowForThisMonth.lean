import VerifiedTalmud.Catalog
/-! 60b:5–6. It is needed for a deficient month, whose next day might be taken as part of the past month. The first flag marks a vow for this month, the second a New Moon counted with the past month. People call it the head of the month, so it begins the new month and the vow for this month ends before it. -/
namespace Talmud.NewMoonOfAVowForThisMonth
open Catalog

def paragraph5 : List String := ["חדש", "זה", "אסור", "בכל", "החדש", "ור\"ח", "להבא:", "פשיטא", "כי", "איצטריכא", "לחדש", "חסר"]
def paragraph6 : List String := ["מהו", "דתימא", "ראש", "חדש", "לשעבר", "הוי", "ולא", "ליתסר", "קמ\"ל", "קרו", "אינשי", "ריש", "ירחא:"]

def words : List String := paragraph5 ++ paragraph6
abbrev endsBeforeNewMoon (thisMonthVow newMoonPrevious : Bool) : Bool := thisMonthVow && !newMoonPrevious

theorem textualCase  :
    ((words.drop 8).take 4 = ["כי", "איצטריכא", "לחדש", "חסר"]) ∧
    (endsBeforeNewMoon true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Bool) :
    ((words.drop 21).take 3 = ["קרו", "אינשי", "ריש"]) ∧
    (endsBeforeNewMoon true false = true ∧ endsBeforeNewMoon false n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.NewMoonOfAVowForThisMonth
