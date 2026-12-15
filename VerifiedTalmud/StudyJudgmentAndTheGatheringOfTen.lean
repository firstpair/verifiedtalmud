import VerifiedTalmud.Catalog
/-! 6a:13–16. The first coordinate marks the Divine Presence and the second the recording of words. Compare only one and two learners. True denotes ten assembled for prayer, false the three judges. Track the time of arrival relative to sitting. -/
namespace Talmud.StudyJudgmentAndTheGatheringOfTen
open Catalog

def paragraph13 : List String := ["ומנין", "שאפילו", "אחד", "שיושב", "ועוסק", "בתורה", "ששכינה", "עמו", "שנאמר", "(שמות", "כ,", "כד)", "בכל", "המקום", "אשר", "אזכיר", "את", "שמי", "אבוא", "אליך", "וברכתיך"]
def paragraph14 : List String := ["וכי", "מאחר", "דאפילו", "חד", "תרי", "מבעיא", "תרי", "מכתבן", "מלייהו", "בספר", "הזכרונות", "חד", "לא", "מכתבן", "מליה", "בספר", "הזכרונות"]
def paragraph15 : List String := ["וכי", "מאחר", "דאפי'", "תרי", "תלתא", "מבעיא", "מהו", "דתימא", "דינא", "שלמא", "בעלמא", "הוא", "ולא", "אתיא", "שכינה", "קמ\"ל", "דדינא", "נמי", "היינו", "תורה"]
def paragraph16 : List String := ["וכי", "מאחר", "דאפי'", "תלתא", "עשרה", "מבעיא", "עשרה", "קדמה", "שכינה", "ואתיא", "תלתא", "עד", "דיתבי:"]

def words : List String := paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16
abbrev study (pairStudy : Bool) := (true, pairStudy)
abbrev presence (ten seated : Bool) := ten || seated

theorem textualCase (p : Bool) :
    ((words.drop 1).take 7 = ["שאפילו", "אחד", "שיושב", "ועוסק", "בתורה", "ששכינה", "עמו"] ∧
     (words.drop 27).take 5 = ["תרי", "מכתבן", "מלייהו", "בספר", "הזכרונות"]) ∧
    ((study p).1 = (study (!p)).1 ∧ (study p).2 ≠ (study (!p)).2) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (s : Bool) :
    ((words.drop 53).take 5 = ["קמ\"ל", "דדינא", "נמי", "היינו", "תורה"] ∧
     (words.drop 64).take 7 = ["עשרה", "קדמה", "שכינה", "ואתיא", "תלתא", "עד", "דיתבי:"]) ∧
    (presence true s ≠ presence false s ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.StudyJudgmentAndTheGatheringOfTen
