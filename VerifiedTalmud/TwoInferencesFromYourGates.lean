import VerifiedTalmud.Catalog
/-! 45b:6–8. For an eligible local gate, distinguish the two proposed sites. The repeated word links the lower verse to the upper. Apply the location analogy first. The possessive supplies the additional exclusion, with the court entrance as the alternative in the preceding teaching. -/
namespace Talmud.TwoInferencesFromYourGates
open Catalog

def paragraph6 : List String := ["מנא", "הני", "מילי", "דתנו", "רבנן", "שעריך", "זה", "שער", "שעבד", "בו", "אתה", "אומר", "שער", "שעבד", "בו", "או", "אינו", "אלא", "שער", "שנידון", "בו"]
def paragraph7 : List String := ["נאמר", "שעריך", "למטה", "ונאמר", "שעריך", "למעלה", "מה", "שעריך", "האמור", "למעלה", "שער", "שעבד", "בו", "אף", "שעריך", "האמור", "למטה", "שער", "שעבד", "בו"]
def paragraph8 : List String := ["דבר", "אחר", "שעריך", "ולא", "שערי", "עובדי", "כוכבים", "האי", "שעריך", "הא", "אפיקתיה", "אם", "כן", "לימא", "קרא", "שער", "מאי", "שעריך", "שמע", "מינה", "תרתי"]

def words : List String := paragraph6 ++ paragraph7 ++ paragraph8
inductive Site where | deed | trial | courtDoor deriving DecidableEq
open Site
abbrev gate (byDeed ownGate : Bool) := if ownGate then (if byDeed then deed else trial) else courtDoor

theorem textualCase (d : Bool) :
    ((words.drop 5).take 5 = ["שעריך", "זה", "שער", "שעבד", "בו"] ∧
     (words.drop 34).take 7 = ["אף", "שעריך", "האמור", "למטה", "שער", "שעבד", "בו"]) ∧
    (gate d true = deed ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (g : Bool) :
    ((words.drop 43).take 5 = ["שעריך", "ולא", "שערי", "עובדי", "כוכבים"] ∧
     (words.drop 52).take 10 = ["אם", "כן", "לימא", "קרא", "שער", "מאי", "שעריך", "שמע", "מינה", "תרתי"]) ∧
    (gate true g ≠ gate true true ↔ g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.TwoInferencesFromYourGates
