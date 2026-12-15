import VerifiedTalmud.Catalog
/-! 128b:18–19. The first flag marks impurity at the size of a lentil, the second impurity by carrying. A creeping animal defiles at a lentil’s size, so one might think it defiles while alive. An animal carcass defiles by carrying, so one might think it defiles while alive; each case was needed. -/
namespace Talmud.AnimalAndCreepingThingWhileAlive
open Catalog

def paragraph18 : List String := ["וצריכא", "דאי", "אשמעינן", "בהמה", "היינו", "טעמא", "דלא", "מטמא", "מחיים", "משום", "דלא", "מטמא", "בכעדשה", "אבל", "שרץ", "דמטמא", "בכעדשה", "אימא", "לטמא", "מחיים"]
def paragraph19 : List String := ["ואי", "אשמועינן", "שרץ", "משום", "דלא", "מטמא", "במשא", "לא", "מטמא", "מחיים", "אבל", "בהמה", "דמטמא", "במשא", "אימא", "תטמא", "מחיים", "צריכא"]

def words : List String := paragraph18 ++ paragraph19
abbrev suspectAlive (lentilSize carrying : Bool) : Bool := lentilSize || carrying

theorem textualCase  :
    ((words.drop 13).take 7 = ["אבל", "שרץ", "דמטמא", "בכעדשה", "אימא", "לטמא", "מחיים"]) ∧
    (suspectAlive true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 30).take 7 = ["אבל", "בהמה", "דמטמא", "במשא", "אימא", "תטמא", "מחיים"]) ∧
    (suspectAlive false true = true ∧ suspectAlive false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AnimalAndCreepingThingWhileAlive
