import VerifiedTalmud.Catalog
/-! 63a:14–15. The flags mark the father’s death and his consent, following the Mishnah’s clauses as written. This is the Gemara’s objection to reading the condition as needing an explicit yes. If the father died, the betrothal stands whatever he had said. -/
namespace Talmud.FatherConsentCondition
open Catalog

def paragraph14 : List String := ["מתני׳", "על", "מנת", "שירצה", "אבא", "רצה", "האב", "מקודשת", "ואם", "לאו", "אינה", "מקודשת", "מת", "האב", "הרי", "זו", "מקודשת", "מת", "הבן", "מלמדין", "האב", "לומר", "שאינו", "רוצה"]
def paragraph15 : List String := ["גמ׳", "מאי", "על", "מנת", "שירצה", "אבא", "אילימא", "עד", "דאמר", "אבא", "אין", "אימא", "מציעתא", "מת", "האב", "הרי", "זו", "מקודשת", "והא", "לא", "אמר", "אין", "אלא"]

def words : List String := paragraph14 ++ paragraph15
abbrev betrothed (fatherDied consented : Bool) := fatherDied || consented

theorem textualCase (c : Bool) :
    ((words.drop 5).take 7 = ["רצה", "האב", "מקודשת", "ואם", "לאו", "אינה", "מקודשת"]) ∧
    (betrothed false c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    ((words.drop 42).take 4 = ["והא", "לא", "אמר", "אין"]) ∧
    (betrothed true c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.FatherConsentCondition
