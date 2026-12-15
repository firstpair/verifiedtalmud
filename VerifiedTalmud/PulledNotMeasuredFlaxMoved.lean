import VerifiedTalmud.Catalog
/-! 84b:5–6. Pulling acquires even without measuring; measuring without pulling does not. The flags mark pulling and measuring. By carrying it from place to place, or, if still attached, by picking any amount of it. -/
namespace Talmud.PulledNotMeasuredFlaxMoved
open Catalog

def paragraph5 : List String := ["מתני'", "המוכר", "פירות", "לחבירו", "משך", "ולא", "מדד", "קנה", "מדד", "ולא", "משך", "לא", "קנה", "אם", "היה", "פיקח", "שוכר", "את", "מקומן"]
def paragraph6 : List String := ["הלוקח", "פשתן", "מחבירו", "הרי", "זה", "לא", "קנה", "עד", "שיטלטלנו", "ממקום", "למקום", "ואם", "היה", "מחובר", "לקרקע", "ותלש", "כל", "שהוא", "קנה:"]

def words : List String := paragraph5 ++ paragraph6
abbrev acquires (pulled measured : Bool) : Bool := pulled || (pulled && measured)
abbrev flaxAcquired (moved attachedAndPicked : Bool) : Bool := moved || attachedAndPicked

theorem textualCase (m : Bool) :
    ((words.drop 4).take 9 = ["משך", "ולא", "מדד", "קנה", "מדד", "ולא", "משך", "לא", "קנה"]) ∧
    (acquires true m = true ∧ acquires false m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (a : Bool) :
    ((words.drop 30).take 7 = ["ואם", "היה", "מחובר", "לקרקע", "ותלש", "כל", "שהוא"]) ∧
    (flaxAcquired false false = false ∧ flaxAcquired false true = true ∧ flaxAcquired true a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.PulledNotMeasuredFlaxMoved
