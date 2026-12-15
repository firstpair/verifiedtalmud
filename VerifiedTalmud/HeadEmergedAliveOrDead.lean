import VerifiedTalmud.Catalog
/-! 46b:3–4. The first flag says the previous birth was a full-term child, the second that its head emerged alive. After a miscarriage the next son is a firstborn for inheritance either way. If it emerged alive, the next son is not a firstborn even for inheritance; if dead, he is. -/
namespace Talmud.HeadEmergedAliveOrDead
open Catalog

def paragraph3 : List String := ["תנן", "הבא", "אחר", "נפלים", "שיצא", "ראשו", "חי", "ובן", "תשעה", "שיצא", "ראשו", "מת", "קתני", "מיהא", "ראשו", "מאי", "ראשו", "רובו"]
def paragraph4 : List String := ["וליתני", "רובו", "בדין", "הוא", "דאיבעי", "ליה", "למיתני", "רובו", "ואיידי", "דקא", "בעי", "למיתני", "סיפא", "בן", "תשעה", "שיצא", "ראשו", "מת", "טעמא", "דראשו", "מת", "הא", "ראשו", "חי", "הבא", "אחריו", "בכור", "לנחלה", "נמי", "לא", "הוי", "תנא", "רישא", "נמי", "ראשו"]

def words : List String := paragraph3 ++ paragraph4
abbrev firstbornForInheritance (fullTerm emergedAlive : Bool) : Bool := !(fullTerm && emergedAlive)

theorem textualCase (a : Bool) :
    ((words.drop 1).take 6 = ["הבא", "אחר", "נפלים", "שיצא", "ראשו", "חי"]) ∧
    (firstbornForInheritance false a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a : Bool) :
    ((words.drop 39).take 10 = ["הא", "ראשו", "חי", "הבא", "אחריו", "בכור", "לנחלה", "נמי", "לא", "הוי"]) ∧
    (firstbornForInheritance true a = !a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.HeadEmergedAliveOrDead
