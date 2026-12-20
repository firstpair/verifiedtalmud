import VerifiedTalmud.Catalog
/-! 28a:17, 28a:18–19, 28a:27. Confine the comparison to the described rescue during a fight. Fix a private rescuer and vary whether another effective means of rescue was available. The continuation answers why the exclusion of an agent can also teach the case of necessity. The agent is exempt in the comparison regardless of the alternative. Rava treats both portions as exempt in the described case. The initially designated portion and the other portion taken by the poor receive the same tax status despite different designations. -/
namespace Talmud.AlternativeRescueAndTheSecondCorner
open Catalog

def paragraph17 : List String := ["ת\"ש", "(דברים", "כה,", "יב)", "וקצתה", "את", "כפה", "ממון", "מאי", "לאו", "בשאינה", "יכולה", "להציל", "ע\"י", "דבר", "אחר", "לא", "שיכולה", "להציל", "ע\"י", "דבר", "אחר"]
def paragraph18 : List String := ["אבל", "אינה", "יכולה", "להציל", "ע\"י", "דבר", "אחר", "פטורה", "אי", "הכי", "אדתני", "סיפא", "ושלחה", "ידה", "פרט", "לשליח", "ב\"ד", "לפלוג", "ולתני", "בדידה", "בד\"א", "בשיכולה", "להציל", "ע\"י", "ד\"א", "אבל", "אינה", "יכולה", "להציל", "ע\"י", "דבר", "אחר", "פטורה"]
def paragraph19 : List String := ["ה\"נ", "קאמר", "בד\"א", "בשיכולה", "להציל", "ע\"י", "דבר", "אחר", "אבל", "אינה", "יכולה", "להציל", "ע\"י", "דבר", "אחר", "נעשה", "ידה", "כשליח", "ב\"ד", "ופטורה"]
def paragraph27 : List String := ["ת\"ש", "בעל", "הבית", "שהניח", "פאה", "מצד", "אחד", "ובאו", "עניים", "ונטלו", "מצד", "אחר", "זה", "וזה", "פאה", "וא\"א", "עביד", "איניש", "דינא", "לנפשיה", "אמאי", "זה", "וזה", "פאה", "לנקוט", "פזרא", "וליתיב"]
def context28ap28 : List String := ["אמר", "רבא", "מאי", "זה", "וזה", "פאה", "לפוטרן", "מן", "המעשר"]
def context28ap29 : List String := ["כדתניא", "המפקיר", "את", "כרמו", "והשכים", "בבקר", "ובצרו", "חייב", "בפרט", "ובעוללות", "ובשכחה", "ובפאה", "ופטור", "מן", "המעשר:"]
def words : List String := paragraph17 ++ paragraph18 ++ paragraph19 ++ paragraph27

def equivalent (alternative : Bool) := !alternative
def payment (agent otherMeans : Bool) := !(agent || equivalent otherMeans)
def titheExempt (designated takenByPoor : Bool) := designated || takenByPoor

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context28ap28.drop 0).take 2 = ["אמר", "רבא"]) else
  false

theorem monetary (other : Bool) :
    ((words.drop 4).take 4 = ["וקצתה", "את", "כפה", "ממון"] ∧
     (words.drop 16).take 6 = ["לא", "שיכולה", "להציל", "ע\"י", "דבר", "אחר"]) ∧
    (payment false other = other) := by
  refine ⟨by decide, ?_⟩
  cases other <;> decide

theorem agent (available : Bool) :
    ((words.drop 36).take 3 = ["פרט", "לשליח", "ב\"ד"] ∧
     (words.drop 70).take 5 = ["נעשה", "ידה", "כשליח", "ב\"ד", "ופטורה"]) ∧
    ((payment false available = payment true available ↔ available = false)) := by
  refine ⟨by decide, ?_⟩
  cases available <;> decide

theorem corners :
    (inPassage «rava» = true ∧
     (context28ap29.drop 12).take 3 = ["ופטור", "מן", "המעשר:"] ∧
     (words.drop 76).take 11 = ["בעל", "הבית", "שהניח", "פאה", "מצד", "אחד", "ובאו", "עניים", "ונטלו", "מצד", "אחר"] ∧
     (words.drop 95).take 4 = ["אמאי", "זה", "וזה", "פאה"]) ∧
    (titheExempt true false = true ∧ titheExempt false true = true ∧ titheExempt false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AlternativeRescueAndTheSecondCorner
