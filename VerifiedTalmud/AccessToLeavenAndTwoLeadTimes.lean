import VerifiedTalmud.Catalog
/-! 6a:9–10, 6a:17. In the answer concerning Rav Ashi, test actual access separately from a title test. The wording about what can be found in one’s possession can exclude the deposit without requiring a general rule of acquisition. The longer interval is illustrated by Moses addressing the second Passover at the first. Rabban Shimon ben Gamliel offers the shorter period and challenges that inference. Count remaining days inclusively. -/
namespace Talmud.AccessToLeavenAndTwoLeadTimes
open Catalog

def paragraph9 : List String := ["למימרא", "דשכירות", "קניא", "והתנן", "אף", "במקום", "שאמרו", "להשכיר", "לא", "לבית", "דירה", "אמרו", "מפני", "שמכניסין", "לתוכו", "ע\"ז", "ואי", "סלקא", "דעתך", "דשכירות", "קניא", "כי", "קא", "מעייל", "לביתיה", "דנפשיה", "קא", "מעייל"]
def paragraph10 : List String := ["שאני", "הכא", "דאפקיה", "רחמנא", "בלשון", "לא", "ימצא", "מי", "שמצוי", "בידך", "יצא", "זה", "שאינו", "מצוי", "בידך"]
def paragraph17 : List String := ["הני", "שלשים", "יום", "מאי", "עבידתייהו", "כדתניא", "שואלין", "ודורשין", "בהלכות", "הפסח", "קודם", "הפסח", "שלשים", "יום", "ר'", "שמעון", "בן", "גמליאל", "אומר", "שתי", "שבתות", "מאי", "טעמא", "דתנא", "קמא"]
def context6ap8 : List String := ["רב", "אשי", "אמר", "לעולם", "אסיפא", "קאי", "והכי", "קאמר", "יחד", "לו", "בית", "אין", "זקוק", "לבער", "שנאמר", "לא", "ימצא", "בבתיכם", "והא", "לאו", "דידיה", "הוא", "דנכרי", "כי", "קא", "מעייל", "לביתא", "דנפשיה", "קא", "מעייל"]
def context6bp1 : List String := ["שהרי", "משה", "עומד", "בפסח", "ראשון", "ומזהיר", "על", "הפסח", "שני", "שנאמר", "(במדבר", "ט,", "ב)", "ויעשו", "בני", "ישראל", "את", "הפסח", "במועדו", "וכתיב", "(במדבר", "ט,", "ו)", "ויהי", "אנשים", "אשר", "היו", "טמאים", "לנפש", "אדם"]
def context6bp2 : List String := ["ור'", "שמעון", "בן", "גמליאל", "אמר", "לך", "איידי", "דאיירי", "במילי", "דפסחא", "מסיק", "להו", "לכל", "מילי", "דפסחא"]
def words : List String := paragraph9 ++ paragraph10 ++ paragraph17

def present (withinControl _title : Bool) := withinControl
def studyWindow (weeks : Bool) (daysBefore : Nat) : Prop :=
  daysBefore ≤ if weeks then 2*7 else 30

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((context6ap8.drop 0).take 3 = ["רב", "אשי", "אמר"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 58).take 3 = ["שמעון", "בן", "גמליאל"]) else
  if p = «moses» then decide ((context6bp1.drop 0).take 2 = ["שהרי", "משה"]) else
  false

theorem rental (c t : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 0).take 3 = ["למימרא", "דשכירות", "קניא"] ∧
     (words.drop 35).take 8 = ["מי", "שמצוי", "בידך", "יצא", "זה", "שאינו", "מצוי", "בידך"]) ∧
    (present c t ≠ t ↔ c ≠ t) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases t <;> decide

theorem weeks (d : Nat) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «moses» = true ∧
     (context6bp2.drop 6).take 1 = ["איידי"] ∧
     (words.drop 53).take 4 = ["קודם", "הפסח", "שלשים", "יום"] ∧
     (words.drop 58).take 6 = ["שמעון", "בן", "גמליאל", "אומר", "שתי", "שבתות"]) ∧
    ((studyWindow false d ∧ ¬ studyWindow true d) ↔ 15 ≤ d ∧ d ≤ 30) := by
  refine ⟨by decide, ?_⟩
  simp [studyWindow] <;> omega

end Talmud.AccessToLeavenAndTwoLeadTimes
