import VerifiedTalmud.Catalog
import VerifiedTalmud.WhichSevenAndWhichRepetitions
/-! 59b:5–6, 59b:20, 59b:25. Apply the previous rule with the earlier audience fixed. The reply differentiates repeating the prohibition itself from mentioning the case only to add a detail such as a timing rule. Rabbi Shimon ben Menasya’s counterfactual gives each person two serpents, one dispatched in each direction. Partitioning the total after the northern assignments leaves just enough for the southern ones. The continuation extends coverage of the preceding class to the sorcery prohibition. Characterize violation of this implication without assuming the converse. -/
namespace Talmud.RepeatingTheWarningItself
open Catalog

def paragraph5 : List String := ["אי", "הכי", "כל", "חדא", "וחדא", "נמי", "נימא", "משום", "מילתא", "איתני"]
def paragraph6 : List String := ["הכי", "קאמר", "אזהרה", "מיהדר", "ומיתנא", "בה", "למה", "לי"]
def paragraph20 : List String := ["תא", "שמע", "(בראשית", "א,", "כח)", "ובכל", "חיה", "הרומשת", "על", "הארץ", "ההוא", "לאתויי", "נחש", "הוא", "דאתא"]
def paragraph25 : List String := ["ר\"ש", "אומר", "אף", "על", "הכישוף:", "מ\"ט", "דר\"ש", "דכתיב"]
def context59ap11 : List String := ["כדר'", "יוסי", "בר'", "חנינא", "דא\"ר", "יוסי", "בר'", "חנינא", "כל", "מצוה", "שנאמרה", "לבני", "נח", "ונשנית", "בסיני", "לזה", "ולזה", "נאמרה"]
def context59bp2 : List String := ["ההוא", "למישרי", "שבת", "הוא", "דאתא", "ביום", "ואפילו", "בשבת"]
def context59bp21 : List String := ["דתניא", "ר\"ש", "בן", "מנסיא", "אומר", "חבל", "על", "שמש", "גדול", "שאבד", "מן", "העולם", "שאלמלא", "(לא)", "נתקלל", "נחש", "כל", "אחד", "ואחד", "מישראל", "היו", "מזדמנין", "לו", "שני", "נחשים", "טובים", "אחד", "משגרו", "לצפון", "ואחד", "משגרו", "לדרום", "להביא", "לו", "סנדלבונים", "טובים", "ואבנים", "טובות", "ומרגליות", "ולא", "עוד", "אלא", "שמפשילין", "רצועה", "תחת", "זנבו", "ומוציא", "בה", "עפר", "לגנתו", "ולחורבתו"]
def context60ap1 : List String := ["(שמות", "כב,", "יז)", "מכשפה", "לא", "תחיה", "וכתיב", "(שמות", "כב,", "יח)", "כל", "שוכב", "עם", "בהמה", "מות", "יומת", "כל", "שישנו", "בכלל", "כל", "שוכב", "עם", "בהמה", "ישנו", "בכלל", "מכשפה", "לא", "תחיה:"]
def words : List String := paragraph5 ++ paragraph6 ++ paragraph20 ++ paragraph25

open WhichSevenAndWhichRepetitions
def repeated (fullWarning addedPoint : Bool) := fullWarning || addedPoint

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((context59ap11.drop 1).take 3 = ["יוסי", "בר'", "חנינא"]) else
  if p = «rabbi-shimon-b-menasya» then decide ((context59bp21.drop 1).take 3 = ["ר\"ש", "בן", "מנסיא"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 33).take 3 = ["ר\"ש", "אומר", "אף"]) else
  false

theorem warning (w d : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     (context59bp2.drop 5).take 3 = ["ביום", "ואפילו", "בשבת"] ∧
     (words.drop 7).take 3 = ["משום", "מילתא", "איתני"] ∧
     (words.drop 12).take 6 = ["אזהרה", "מיהדר", "ומיתנא", "בה", "למה", "לי"]) ∧
    (both true (repeated w d) ≠ both true w ↔ w = false ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases d <;> decide

theorem serpent (n : Nat) :
    (inPassage «rabbi-shimon-b-menasya» = true ∧
     (words.drop 28).take 5 = ["ההוא", "לאתויי", "נחש", "הוא", "דאתא"]) ∧
    (2*n - n = n ∧ (2*n = 0 ↔ n = 0)) := by
  refine ⟨by decide, ?_⟩
  omega

theorem adjacentWarnings (a b : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (context60ap1.drop 16).take 12 = ["כל", "שישנו", "בכלל", "כל", "שוכב", "עם", "בהמה", "ישנו", "בכלל", "מכשפה", "לא", "תחיה:"] ∧
     (words.drop 33).take 5 = ["ר\"ש", "אומר", "אף", "על", "הכישוף:"]) ∧
    (¬ (a = true → b = true) ↔ a = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.RepeatingTheWarningItself
