import VerifiedTalmud.Catalog
/-! 54a:7–8. The first flag marks a levir fully awake, the second one dozing. “Her husband’s brother shall come in to her” requires intent to the act, so one asleep does not acquire. It speaks of dozing, which Rav Ashi describes as asleep and not asleep, awake and not awake; such a levir acquires. -/
namespace Talmud.SleepingOrDozingLevir
open Catalog

def paragraph7 : List String := ["גופא", "אמר", "רב", "יהודה", "ישן", "לא", "קנה", "ביבמתו", "דאמר", "קרא", "יבמה", "יבא", "עליה", "עד", "דמכוין", "לה", "לשם", "ביאה", "והתניא", "בין", "ער", "[בין", "ישן", "אימא", "בין", "ערה", "בין", "ישנה"]
def paragraph8 : List String := ["והתניא", "בין", "ער]", "הוא", "בין", "ישן", "הוא", "בין", "ערה", "היא", "בין", "ישנה", "היא", "הכא", "במאי", "עסקינן", "במתנמנם", "ה\"ד", "מתנמנם", "אמר", "רב", "אשי", "נים", "ולא", "נים", "תיר", "ולא", "תיר", "כגון", "דקרו", "ליה", "ועני", "ולא", "ידע", "לאהדורי", "סברא", "וכי", "מדכרו", "ליה", "מדכר"]

def words : List String := paragraph7 ++ paragraph8
abbrev acquires (awake dozing : Bool) := awake || dozing

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 1).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rav-ashi» then decide ((words.drop 47).take 3 = ["אמר", "רב", "אשי"]) else
  false

theorem textualCase (a d : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 4).take 4 = ["ישן", "לא", "קנה", "ביבמתו"]) ∧
    (acquires a d = false ↔ (a = false ∧ d = false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases d <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 41).take 4 = ["הכא", "במאי", "עסקינן", "במתנמנם"]) ∧
    (acquires a true = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.SleepingOrDozingLevir
